import Lean.Elab.Command
import LeapsInBounds.Proofs.Z14129.BlobDec
open Lean Elab Command
namespace G91
-- Elaboration-time declaration generation, used only to fit the
-- 500 kB evidence cap (cf. BookRamseyMore #589, B315 #641).
-- `¡gen "blob" n` decodes the blob to n bytes of ordinary Lean
-- source text, then parses and elaborates its commands one by one
-- in the current scope, exactly as if they were written here.
-- The parser environment is refreshed before every command, so
-- notation/macro/elab definitions inside the generated source take
-- effect for the commands after them, as in a plain file.
-- Blob format (decoder in BlobDec.lean, `toks`): base-92 digits
-- (printable ASCII except '"' and '\\') carrying an arithmetic-coded
-- LZ77 token stream: each token is a flag bit (0 = literal byte,
-- 1 = match: length-2 and distance, unary bucket + extra bits),
-- with adaptive context models for flag/literal/match bits.
-- Decoding is deterministic and total: it either produces exactly
-- the n source bytes or the elaboration fails. The kernel checker
-- replays every declaration this produces; nothing here is trusted.
def dzBytes (s : String) (n : Nat) : Array Nat :=
  let dg := fun (c : Char) =>
    if c.toNat < 34 then c.toNat - 33
    else if c.toNat < 92 then c.toNat - 34
    else c.toNat - 35
  let ds := (s.toList.map dg).toArray
  (toks n n 0 0 #[]).run
    { code := ds[0]! * 778688 + ds[1]! * 8464 + ds[2]! * 92 + ds[3]!,
      R := 71639296, di := 4, ct := Array.replicate 67120 2049, ds := ds } |>.1
def dzStr (s : String) (n : Nat) : String :=
  let bytes := (dzBytes s n).map (fun b => UInt8.ofNat b)
  match String.fromUTF8? ⟨bytes⟩ with
  | some src => src
  | none => panic! "¡gen: decoded bytes are not valid UTF-8"
partial def genLoop (ictx : Parser.InputContext)
    (mps : Parser.ModuleParserState) : CommandElabM Unit := do
  let env ← getEnv
  let (stx, mps', msgs) :=
    Parser.parseCommand ictx { env := env, options := ← getOptions } mps {}
  if msgs.hasErrors then
    let pos := (msgs.toList.head?.map (·.pos)).getD ⟨0, 0⟩
    throwError "¡gen: parse error in generated source at {pos.line}:{pos.column}"
  if stx.isOfKind ``Parser.Command.eoi then
    pure ()
  else
    elabCommand stx
    genLoop ictx mps'
elab "¡gen" s:str n:num : command => do
  let src := dzStr s.getString n.getNat
  -- Linters would map generated-source positions into this file
  -- (and can panic on UTF-8 boundaries); they add nothing here.
  -- Disable for the generated commands only, keeping any namespace
  -- or open changes they make, as if written inline.
  let savedOpts := (← getScope).opts
  modifyScope (fun sc => { sc with opts := sc.opts.setBool `linter.all false })
  try
    genLoop (Parser.mkInputContext src "<gen>") {}
  finally
    modifyScope (fun sc => { sc with opts := savedOpts })
end G91
