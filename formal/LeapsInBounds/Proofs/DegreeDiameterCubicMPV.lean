module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.DegreeDiameterCubicReduce
public import LeapsInBounds.Proofs.CubicMoore
public import LeapsInBounds.Proofs.CubicEven
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic

/-!
# `N(3, k) ≤ M(3, k) - 6` for `5 ≤ k ≤ 10` (Miller–Pineda-Villavicencio 2009)

`CubicDefectFour.Def4.false_`: no cubic graph of diameter at most `k ≥ 5` has
`M(3, k) - 4 = 3 · 2^k - 6` vertices. Together with `N(3, k) ≤ M - 2` (`CubicMoore.upper_M2`, no
Moore graph), the defect-2 result (`no_defect_two`, Jørgensen), the parity of cubic graphs and the
small size of non-regular ones (`upper_of_no_defect_two_four`), this gives
`N(3, k) ≤ M - 6 = 3 · 2^k - 8`.
-/

public section

namespace LeapsInBounds.Proofs.DegreeDiameterCubicMPV

open SimpleGraph Finset LeapsInBounds.Proofs.DegreeDiameterMoore
  LeapsInBounds.Proofs.DegreeDiameterCubicReduce LeapsInBounds.Proofs.CubicLayers
  LeapsInBounds.Proofs.CubicDefectFour LeapsInBounds.Proofs.CubicDefectTwo

/-- No cubic graph of diameter at most `k ≥ 4` has `3 · 2^k - 4` vertices. -/
theorem no_defect_two (k : ℕ) (hk : 4 ≤ k) (m : ℕ) (G : SimpleGraph (Fin m))
    (hG : DegreeDiameter.HasDegreeDiameter G 3 k) (hreg : ∀ v, (G.neighborSet v).ncard = 3) :
    m ≠ 3 * 2 ^ k - 4 := by
  classical
  intro hm
  obtain ⟨-, hdiam⟩ := hG
  have hP : 16 ≤ 2 ^ k := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hm0 : 0 < m := by omega
  have hne : Nonempty (Fin m) := ⟨⟨0, hm0⟩⟩
  have hnc (w : Fin m) : (G.neighborSet w).ncard = G.degree w := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
  have hD : Def2 G k := by
    refine ⟨⟨fun u v => (hdiam u v).choose.reachable⟩, fun w => by rw [← hnc w]; exact hreg w,
      fun x w => ?_, ?_, hk⟩
    · obtain ⟨p, hp⟩ := hdiam x w
      exact (dist_le p).trans hp
    · rw [Fintype.card_fin, hm, Nat.cast_sub (by omega)]
      push_cast; ring
  exact CubicJorgensen.Def2.def2_false hD

/-- No cubic graph of diameter at most `k ≥ 5` has `3 · 2^k - 6` vertices. -/
theorem no_defect_four (k : ℕ) (hk : 5 ≤ k) (m : ℕ) (G : SimpleGraph (Fin m))
    (hG : DegreeDiameter.HasDegreeDiameter G 3 k) (hreg : ∀ v, (G.neighborSet v).ncard = 3) :
    m ≠ 3 * 2 ^ k - 6 := by
  classical
  intro hm
  obtain ⟨-, hdiam⟩ := hG
  have hP : 32 ≤ 2 ^ k := by
    calc 32 = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hm0 : 0 < m := by omega
  have hne : Nonempty (Fin m) := ⟨⟨0, hm0⟩⟩
  have hnc (w : Fin m) : (G.neighborSet w).ncard = G.degree w := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
  have hD : Def4 G k := by
    refine ⟨⟨fun u v => (hdiam u v).choose.reachable⟩, fun w => by rw [← hnc w]; exact hreg w,
      fun x w => ?_, ?_, hk⟩
    · obtain ⟨p, hp⟩ := hdiam x w
      exact (dist_le p).trans hp
    · rw [Fintype.card_fin, hm, Nat.cast_sub (by omega)]
      push_cast; ring
  exact hD.false_

/-- `N(3, k) ≤ M - 6` from `N(3, k) ≤ M - 2`, for `k ≥ 5`. -/
theorem upper_M6 (k : ℕ) (hk : 5 ≤ k) (hM2 : DegreeDiameter.UpperBound 3 k (3 * 2 ^ k - 4)) :
    DegreeDiameter.UpperBound 3 k (3 * 2 ^ k - 8) :=
  upper_of_no_defect_two_four k (by omega) hM2
    (no_defect_two k (by omega)) (no_defect_four k hk)

/-! Certificates, one per constant: `M(3, k) - 6 = 3 · 2^k - 8`. -/

theorem upper_3_5 : DegreeDiameter.UpperBound 3 5 88 := by
  simpa using upper_M6 5 le_rfl (CubicMoore.upper_M2 5 (by norm_num) (by norm_num))
theorem upper_3_6 : DegreeDiameter.UpperBound 3 6 184 := by
  simpa using upper_M6 6 (by norm_num) (CubicMoore.upper_M2 6 (by norm_num) (by norm_num))
theorem upper_3_7 : DegreeDiameter.UpperBound 3 7 376 := by
  simpa using upper_M6 7 (by norm_num) (CubicMoore.upper_M2 7 (by norm_num) (by norm_num))
theorem upper_3_8 : DegreeDiameter.UpperBound 3 8 760 := by
  simpa using upper_M6 8 (by norm_num) (CubicMoore.upper_M2 8 (by norm_num) (by norm_num))
theorem upper_3_9 : DegreeDiameter.UpperBound 3 9 1528 := by
  simpa using upper_M6 9 (by norm_num) (CubicMoore.upper_M2 9 (by norm_num) (by norm_num))
theorem upper_3_10 : DegreeDiameter.UpperBound 3 10 3064 := by
  simpa using upper_M6 10 (by norm_num) (CubicMoore.upper_M2 10 (by norm_num) (by norm_num))

end LeapsInBounds.Proofs.DegreeDiameterCubicMPV
