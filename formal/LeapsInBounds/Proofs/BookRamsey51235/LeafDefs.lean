module

public import LeapsInBounds.Proofs.BookRamsey51235.CellDefs
public import LeapsInBounds.Proofs.BookRamseyGen.SumRows

/-!
# R(B_5, B_12) <= 35: the leaf test of the 888 histograms

A leaf entry is a histogram over `vals` (degrees `9..22`), written by its nonzero entries `[i₁, c₁, i₂, c₂, ...]`
(`hvOf`), and a leaf list with every run of `k` zeros written as `0, k` (`unRle`). The leaf list names an upstream
check as in `BookRamseyGen.LeafCert.leafDec`: `[]` is `triCheck 6`, and `[5000, k, ...]` is `sumCheck` with `k`
multipliers of eight entries (`leafR`, `leafR_sound`). `leafOK` also accepts the three histograms excluded separately
(`special`: `14^1 15^34`, `14^3 15^32` and `14^5 15^30`).

`zzL`, `blocksL` and `mulL` are `zzN`, `blocksN` and `mulN` of `LeafCert`, restated so that only the `tri` and `sum`
checks are imported.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey51235
open LeapsInBounds.Proofs.BookRamseyGen

/-- The entry `c` of index `i` in a list of pairs `[i₁, c₁, i₂, c₂, ...]`, or `0`. -/
def pairGet (i : ℕ) : List ℕ → ℕ
  | a :: c :: t => if a = i then c else pairGet i t
  | _ => 0

/-- The histogram over `vals` with the nonzero entries `s`. -/
def hvOf (s : List ℕ) : List ℕ := (List.range 14).map (fun i => pairGet i s)

/-- The nonzero entries of a histogram over `vals`. -/
def spOf (hv : List ℕ) : List ℕ :=
  ((List.range 14).filter (fun i => hv.getD i 0 != 0)).flatMap (fun i => [i, hv.getD i 0])

/-- A list with every pair `0, k` replaced by `k` zeros. -/
def unRle : List ℕ → List ℕ
  | 0 :: k :: t => List.replicate k 0 ++ unRle t
  | a :: t => a :: unRle t
  | [] => []

/-- A signed number: `2z` for `z ≥ 0`, `-2z - 1` for `z < 0`. -/
def zzL (n : ℕ) : ℤ := if n % 2 = 0 then ((n / 2 : ℕ) : ℤ) else -(((n + 1) / 2 : ℕ) : ℤ)

/-- `k` blocks of length `w`. -/
def blocksL (w : ℕ) : ℕ → List ℕ → List (List ℕ)
  | 0, _ => []
  | k + 1, l => l.take w :: blocksL w k (l.drop w)

/-- A multiplier `[d, α, β, p, q, r, t, u]`, the seven multipliers signed. -/
def mulL : List ℕ → ℤ × Mul7
  | [d, a, b, p, q, r, t, u] => (d, ⟨zzL a, zzL b, zzL p, zzL q, zzL r, zzL t, zzL u⟩)
  | _ => (0, ⟨0, 0, 0, 0, 0, 0, 0⟩)

/-- The upstream check named by a leaf list. -/
def leafR (hv h : List ℕ) : Bool :=
  match h with
  | c :: t =>
    if c / 1000 = 5 then
      decide ((clsOf vals hv).map Prod.fst).Nodup && sumCheck (clsOf vals hv) ((blocksL 8 (t.headD 0) t.tail).map mulL) []
    else triCheck 6 (clsOf vals hv)
  | [] => triCheck 6 (clsOf vals hv)

theorem leafR_sound (hv h : List ℕ) (hc : leafR hv h = true) : NoHist vals hv := by
  unfold leafR at hc
  split at hc
  · split_ifs at hc
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact noHist_of_sum vals hv _ _ hc.1 hc.2
    · exact noHist_of_tri vals hv 6 hc
  · exact noHist_of_tri vals hv 6 hc

def h1434 : List ℕ := [0, 0, 0, 0, 0, 1, 34, 0, 0, 0, 0, 0, 0, 0]
def h1432 : List ℕ := [0, 0, 0, 0, 0, 3, 32, 0, 0, 0, 0, 0, 0, 0]
def h1430 : List ℕ := [0, 0, 0, 0, 0, 5, 30, 0, 0, 0, 0, 0, 0, 0]

/-- The three histograms excluded by separate arguments. -/
def special (hv : List ℕ) : Bool := hv == h1434 || hv == h1432 || hv == h1430

/-- The test of one leaf entry. -/
def leafOK (e : List ℕ × List ℕ) : Bool := special (hvOf e.1) || leafR (hvOf e.1) (unRle e.2)

end LeapsInBounds.Proofs.BookRamsey51235
