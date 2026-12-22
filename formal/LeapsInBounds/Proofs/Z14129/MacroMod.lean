import Lean.Elab.Command
open Lean Elab Command
-- hs85: imported-module version of hs84 pair macro. Registry is a
-- SimplePersistentEnvExtension (zero per-pair bytes, persists across
-- imports); hs84 marker-def scan was prototype-only. `pair n8 <9-decl>`
-- elaborates the decl as written, then the generated 8-core copy, and
-- registers n9->n8. `pairReg n9 n8` registers a pair that stays
-- double-written (structural tier) so later templates rewrite refs to it.
-- `pairK` = Fuel profile (only 9->8, 511->255). Markers: K9 = literal 9
-- in both cores, K5 = 5 in 9-core / 6 in 8-core.
notation "K9" => 9
notation "K5" => 5
notation "K6" => 6
initialize pairExt : SimplePersistentEnvExtension (String × String)
    (Array (String × String)) ← registerSimplePersistentEnvExtension {
  addEntryFn := Array.push
  addImportedFn := fun as => as.foldl (fun r es => es.foldl Array.push r) #[] }
def pairSeed : List (String × String) :=
  [("nj","nc"),("kj","ki"),("ld","kv"),("ru","pu"),("ph","om"),("u8","ul"),
   ("l9","l3"),("l7","l5"),("xi","xq"),("u0","tu"),("r7","rq"),("py","ry"),
   ("q2","qc"),("x9","xo"),("tg","ur"),("lh","vb"),("rm","rr"),("sb","q9"),
   ("nm","m9"),("ro","rF"),("jo","jn"),("xt","yn"),("qi","r6"),("ra","rj"),
   ("sa","qh"),("yf","wj"),("tn","ve"),("wl","wd"),("K9","K9"),("K5","K6"),
   ("Front9.o3","r5")]
def mapComp (reg : Array (String × String)) (s : String) : String :=
  match (reg.toList ++ pairSeed).find? (·.1 == s) with
  | some (_, t) => t
  | none =>
    if s.endsWith "9" && 1 < s.length then String.ofList (s.toList.dropLast) ++ "8"
    else (s.replace "512" "256").replace "511" "255"
def mapName (reg : Array (String × String)) (n : Name) : Name :=
  match pairSeed.find? (·.1 == n.toString) with
  | some (_, t) => (t.splitOn ".").foldl Name.str Name.anonymous
  | none => ((n.toString.splitOn ".").map (mapComp reg)).foldl Name.str Name.anonymous
def mapAtom (keep : Bool) (s : String) : String :=
  match s with
  | "9" => "8" | "511" => "255"
  | "512" => if keep then s else "256"
  | "255" => if keep then s else "127"
  | "12" => if keep then s else "11"
  | "8" => if keep then s else "7"
  | "ˉ" => "˙"
  | _ => s
-- *9 notations (S9, A9, ...) are single-atom syntax nodes, not idents;
-- replace the whole node by the C8 constant ident. ˉ (512) -> 256 literal.
def notationMap : List (String × String) :=
  [("S9","C8.St"),("A9","C8.ac"),("B9","C8.aa"),("D9","C8.bl"),("E9","C8.ar"),
   ("G9","C8.bg"),("H9","C8.ah"),("I9","C8.bi"),("J9","C8.bj"),("M9","C8.bm"),
   ("N9","C8.cj"),("O9","C8.ao"),("R9","C8.kr"),("Z9","C8.bz")]
partial def xform (keep : Bool) (reg : Array (String × String)) (stx : Syntax) : Syntax :=
  match stx with
  | .ident _ _ n _ => if n.isAnonymous then stx
      else let n' := mapName reg n; if n' == n then stx else mkIdent n'
  | .atom info s => .atom info (mapAtom keep s)
  | .node info k args =>
      match args with
      | #[.atom _ a] =>
          match notationMap.find? (·.1 == a) with
          | some (_, t) => mkIdent ((t.splitOn ".").foldl Name.str Name.anonymous)
          | none => if a == "ˉ" then Syntax.mkNumLit (if keep then "512" else "256")
                    else if a == "K5" then Syntax.mkNumLit "6"
                    else if a == "K9" then Syntax.mkNumLit "9"
                    else .node info k (args.map (xform keep reg))
      | _ => .node info k (args.map (xform keep reg))
  | .missing => stx
-- first ident preceded by @/§/theorem/def/abbrev (the decl name), else first ident
partial def declName? : Syntax → StateM (Option String × Option String) Unit
  | .ident _ _ n _ => do
      let (prev, found) ← get
      if found.isNone && (prev == some "@" || prev == some "§" || prev == some "theorem"
          || prev == some "def" || prev == some "abbrev") then
        set (prev, some n.toString)
      else if found.isNone && prev.isNone then set (some n.toString, found)
  | .atom _ s => do
      let (_, found) ← get; set (some s, found)
  | .node _ _ args => args.forM declName?
  | .missing => pure ()
def pairImpl (keep : Bool) (n8 : Ident) (cmd : Syntax) : CommandElabM Unit := do
  let (_, found) := (declName? cmd).run (none, none) |>.2
  let some n9 := found | throwError "pair: decl name not found"
  elabCommand cmd
  modifyEnv (pairExt.addEntry · (n9, n8.getId.toString))
  elabCommand (xform keep (pairExt.getState (← getEnv)) cmd)
elab "pair" n8:ident cmd:command : command => pairImpl false n8 cmd
elab "pairK" n8:ident cmd:command : command => pairImpl true n8 cmd
elab "pairReg" n9:ident n8:ident : command =>
  modifyEnv (pairExt.addEntry · (n9.getId.toString, n8.getId.toString))
