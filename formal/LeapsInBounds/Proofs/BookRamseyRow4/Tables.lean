module

public import LeapsInBounds.Proofs.BookRamseyRow4.Retained

@[expose] public section

/-!
# The row `m = 4`: the retained maximum degrees

For `n = 12, 13, 14, 19, 20` the Goodman budget and the maximum-degree screen (`retained`, one kernel evaluation
each) leave a single maximum degree `k`: 13, 13, 14, 16, 17. The cells are then closed by structure arguments. The cut
parameter is `t = k - 6` above `n + 6`, and `t = 12` at `(19, k = 20)`.
-/

namespace LeapsInBounds.Proofs.BookRamseyRow4

open LeapsInBounds.Proofs.BookRamseyWeighted

theorem table12_ok : rowTable 12 32 13 14 [7, 8, 10, 11, 12] = true := by decide
theorem table13_ok : rowTable 13 34 13 14 [6, 8, 9, 10, 12, 13] = true := by decide
theorem table14_ok : rowTable 14 36 14 15 [7, 9, 10, 12, 13, 14] = true := by decide
theorem table19_ok : rowTable 19 45 16 17 [7, 9, 11, 12, 14, 16, 17, 18, 19] = true := by decide
theorem table20_ok : rowTable 20 47 17 18 [8, 11, 12, 14, 15, 17, 18, 19, 20] = true := by decide


theorem retained12 {A : Fin 32 → Fin 32 → ℤ} (h : Avoiding 3 (12 - 1) A) :
    ∃ u, (∀ v, deg A v ≤ deg A u) ∧ deg A u = 13 := by
  obtain ⟨u, hm, h1, h2⟩ := retained table12_ok (by norm_num) h; exact ⟨u, hm, by push_cast at h1 h2; omega⟩

theorem retained13 {A : Fin 34 → Fin 34 → ℤ} (h : Avoiding 3 (13 - 1) A) :
    ∃ u, (∀ v, deg A v ≤ deg A u) ∧ deg A u = 13 := by
  obtain ⟨u, hm, h1, h2⟩ := retained table13_ok (by norm_num) h; exact ⟨u, hm, by push_cast at h1 h2; omega⟩

theorem retained14 {A : Fin 36 → Fin 36 → ℤ} (h : Avoiding 3 (14 - 1) A) :
    ∃ u, (∀ v, deg A v ≤ deg A u) ∧ deg A u = 14 := by
  obtain ⟨u, hm, h1, h2⟩ := retained table14_ok (by norm_num) h; exact ⟨u, hm, by push_cast at h1 h2; omega⟩

theorem retained19 {A : Fin 45 → Fin 45 → ℤ} (h : Avoiding 3 (19 - 1) A) :
    ∃ u, (∀ v, deg A v ≤ deg A u) ∧ deg A u = 16 := by
  obtain ⟨u, hm, h1, h2⟩ := retained table19_ok (by norm_num) h; exact ⟨u, hm, by push_cast at h1 h2; omega⟩

theorem retained20 {A : Fin 47 → Fin 47 → ℤ} (h : Avoiding 3 (20 - 1) A) :
    ∃ u, (∀ v, deg A v ≤ deg A u) ∧ deg A u = 17 := by
  obtain ⟨u, hm, h1, h2⟩ := retained table20_ok (by norm_num) h; exact ⟨u, hm, by push_cast at h1 h2; omega⟩

end LeapsInBounds.Proofs.BookRamseyRow4
