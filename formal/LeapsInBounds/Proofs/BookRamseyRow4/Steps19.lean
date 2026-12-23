module

public import LeapsInBounds.Proofs.BookRamseyRow4.Mask19

@[expose] public section

/-!
# `(4,19)@45`: every red edge is tight

The local graphs have girth six (`Loc19`), there is no two-page edge (`no_two_page`, the double tree) and no one-page
edge (`no_one_page`, the Heawood six-sets). So every red edge has `D ∈ {0, 3}`, and `r_v = 3 · #(zero-page edges at
v) ≤ 4`. But `r_v = 3k - 2e(H_v)` is even, so `r_v = 0` and every red edge is tight.
-/

namespace LeapsInBounds.Proofs.BookRamseyRow4.C19

open Finset LeapsInBounds.Proofs.BookRamseyWeighted LeapsInBounds.Proofs.BookRamseyRow4.Sign

variable {A : Fin 45 → Fin 45 → ℤ}

theorem red_03 (h : Avoiding 3 (19 - 1) A) {x y : Fin 45} (hxy : A x y = 1) :
    deficit 3 (19 - 1) A x y = 0 ∨ deficit 3 (19 - 1) A x y = 3 := by
  have c := red_common h x y hxy
  have d0 := Dnn19 h x y
  have c0 : 0 ≤ common A x y := by
    unfold common; exact sum_nonneg (fun m _ => mul_nonneg (Ann h x m) (Ann h m y))
  have c3 := red3 h hxy
  rcases (by omega : common A x y = 0 ∨ common A x y = 1 ∨ common A x y = 2 ∨ common A x y = 3) with
    e | e | e | e
  · right; linarith
  · exact (no_one_page h hxy e).elim
  · exact (no_two_page h hxy e).elim
  · left; linarith

/-- Steps 2–5: every red edge is tight. -/
theorem red_tight19 (h : Avoiding 3 (19 - 1) A) {x y : Fin 45} (hxy : A x y = 1) :
    deficit 3 (19 - 1) A x y = 0 := by
  rcases red_03 h hxy with e | e
  · exact e
  · exfalso
    have hreg := reg19 h
    have le := red_def_le h hreg x
    have hb : beta 45 3 (19 - 1) 16 = 4 := by norm_num [beta]
    rw [hb] at le
    have nn : ∀ m, 0 ≤ A x m * deficit 3 (19 - 1) A x m := fun m => mul_nonneg (Ann h x m) (Dnn19 h x m)
    have ge : 3 ≤ redDef 19 A x := by
      have := single_le_sum (fun m (_ : m ∈ univ) => nn m) (mem_univ y)
      rw [hxy, e] at this; unfold redDef; linarith
    have dv : (3 : ℤ) ∣ redDef 19 A x := by
      unfold redDef
      apply dvd_sum; intro m _
      rcases h.binary x m with e1 | e1
      · rw [e1]; simp
      · rcases red_03 h e1 with e2 | e2 <;> rw [e1, e2] <;> norm_num
    have r3 : redDef 19 A x = 3 := by
      obtain ⟨c, hc⟩ := dv; omega
    have ev := triAt_even h x
    have := red_def_eq h hreg x
    rw [r3] at this
    obtain ⟨c, hc⟩ := ev
    omega

end LeapsInBounds.Proofs.BookRamseyRow4.C19
