module
public import LeapsInBounds.Proofs.BookRamsey713.Batch0
public import LeapsInBounds.Proofs.BookRamseyClasses.Cover5
public import LeapsInBounds.Proofs.BookRamseyClasses.Sym
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey713
open LeapsInBounds.Proofs.BookRamseyClasses LeapsInBounds.Proofs.BookRamseyRooted
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
def b1 : List Case := [cu17_18_40]
theorem ou17_18_40 : caseOk 5 100 41 cu17_18_40 = true := by decide +kernel
theorem ok1 : b1.all (caseOk 5 100 41) = true := by
  simp only [b1, List.all_cons, List.all_nil, Bool.and_self, ou17_18_40]
theorem w1_0 : packedOk 5 100 41 b1 ((reps5.drop 0).take 136) = true := by decide +kernel
theorem w1_1 : packedOk 5 100 41 b1 ((reps5.drop 136).take 136) = true := by decide +kernel
theorem w1_2 : packedOk 5 100 41 b1 ((reps5.drop 272).take 136) = true := by decide +kernel
theorem w1_3 : packedOk 5 100 41 b1 ((reps5.drop 408).take 136) = true := by decide +kernel
theorem wk1 (k : ℕ) (hk : k < 4) : packedOk 5 100 41 b1 ((reps5.drop (136 * k)).take 136) = true := by
  match k, hk with
  | 0, _ => exact w1_0
  | 1, _ => exact w1_1
  | 2, _ => exact w1_2
  | 3, _ => exact w1_3
  | k + 4, h => exact absurd h (by omega)
theorem ex1 (C : Case) (h : C ∈ b1) (neg : cb C.k (C.M : ℤ) 5 (fun i => C.bnd.getD i 0) < 0) : Excluded 5 C :=
  excluded_of_packed (z := 5) (by decide) (by decide) moves5 reps5 full5 100 41 shift5 (by decide) b1 (by decide) ok1 136 4 wk1 (by decide +kernel) C h neg
theorem vu17_18_40 : ∀ H ∈ reps5, valueQ 5 cu17_18_40 H ≤ cu17_18_40.bnd.getD (redsL 5 H) 0 :=
  values_of_packed (z := 5) (B := 100) (M := 41) (by decide) shift5 (by decide) b1 (by decide) ok1 reps5 136 4 (by decide +kernel) wk1 cu17_18_40 (show cu17_18_40 ∈ b1 from .head _)
theorem nsu17_18_40 : ∀ t < 4, noSize i27 t = true := by
  intro t ht
  match t, ht with
  | 0, _ => exact (by decide +kernel : noSize i27 0 = true)
  | 1, _ => exact (by decide +kernel : noSize i27 1 = true)
  | 2, _ => exact (by decide +kernel : noSize i27 2 = true)
  | 3, _ => exact (by decide +kernel : noSize i27 3 = true)
  | k + 4, h => exact absurd h (by omega)
theorem fu17_18_40 (w : ℕ) (neg : cb w 41 5 (fun i => cu17_18_40.bnd.getD i 0) < 0) :
    Excluded 5 (mkCase ⟨7,13,41,w,17,18,19,19,false⟩ i27 cu17_18_40.bnd cu17_18_40.salt) :=
  excluded_any (z := 5) (by decide) moves5 reps5 full5 ⟨7,13,41,29,17,18,19,19,false⟩ i27 cu17_18_40.bnd cu17_18_40.salt w nsu17_18_40 vu17_18_40 neg
end LeapsInBounds.Proofs.BookRamsey713
