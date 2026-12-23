module

public import LeapsInBounds.Proofs.BookRamseyRow4.Nine13

@[expose] public section

/-!
# `R(B_4, B_13) ≤ 34`

The assembly: the rounded sign sum (`regular_sign_sum`, `hP13`) with the traces of `Base13` and the constraints on `(j, P)` of `Nine13`
contradicts `end13`.
-/

namespace LeapsInBounds.Proofs.BookRamseyRow4.C13

open Finset LeapsInBounds.Proofs.BookRamseyWeighted LeapsInBounds.Proofs.BookRamseyRow4.Sign

variable {A : Fin 34 → Fin 34 → ℤ}

theorem no_avoiding13 (h : Avoiding 3 (13 - 1) A) : False := by
  have hreg := reg13 h
  have ea : (2 * (13 : ℤ) - (((34 : ℕ) : ℤ) - 1 - 13) - 3 : ℤ) = 3 := by norm_num
  have ev : (((2 * (13 : ℤ) - (((34 : ℕ) : ℤ) - 1 - 13) - 3) ^ 2 +
      4 * (13 - (2 * 13 - (((34 : ℕ) : ℤ) - 1 - 13))) : ℤ) : ℝ) = 37 := by push_cast; norm_num
  have eb : ((beta 34 3 (13 - 1) 13 : ℤ) : ℝ) = 3 := by norm_num [beta]
  have ez : (((2 * (13 : ℤ) + (2 * 13 - (((34 : ℕ) : ℤ) - 1 - 13) - 3)) : ℤ) : ℝ) = 29 := by push_cast; norm_num
  obtain ⟨p, hp⟩ := regular_sign_sum (N := 34) (n := 13) (k := 13) (by norm_num) h hreg (by norm_num [beta])
    (21 / 40) (2 / 5) (19 / 5000) (by
      intro y h1 h2
      simp only [ev, eb] at h1 h2 ⊢
      exact hP13 y (by linarith) (by linarith))
  rw [ev, eb, ez, ea] at hp
  rw [trace0 h, trace1 h] at hp
  obtain ⟨t2lo, t2hi⟩ := trace2 h
  obtain ⟨n1, n2, n3⟩ := nine h
  obtain ⟨c, hc⟩ := J2_even h
  have hj : J2 A = 2 * (J2 A / 2) := by omega
  apply end13 p (J2 A / 2) (Pc A) ((Zm 3 A * Dm 13 A ^ 2).trace - 29 * 3 ^ 2) (by linarith)
    (by
      have : (J2 A : ℝ) = 2 * ((J2 A / 2 : ℕ) : ℝ) := by exact_mod_cast hj
      rw [this] at t2hi; linarith)
    (P_dvd h) (by have := PJ_le h; omega) n1 n2 n3
  convert hp using 2; push_cast; ring

end LeapsInBounds.Proofs.BookRamseyRow4.C13

namespace LeapsInBounds.Proofs.BookRamseyRow4

open LeapsInBounds.Proofs.BookRamseyWeighted in
theorem book_ramsey_4_13_upper : LeapsInBounds.BookRamsey.UpperBound 4 13 34 :=
  upperBound_of_no_avoiding (r := 3) (b := 12) (by norm_num) (by norm_num)
    (fun _ h => C13.no_avoiding13 (by simpa using h))

end LeapsInBounds.Proofs.BookRamseyRow4
