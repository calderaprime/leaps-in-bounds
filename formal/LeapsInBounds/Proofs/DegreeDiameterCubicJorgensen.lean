module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.DegreeDiameterCubicReduce
public import LeapsInBounds.Proofs.DegreeDiameterCubicDamerell
public import LeapsInBounds.Proofs.CubicJorgensen
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic

/-!
# `N(3, k) ≤ M(3, k) - 4` for `4 ≤ k ≤ 10` (Jørgensen 1992)

`CubicJorgensen.Def2.def2_false`: no cubic graph of diameter at most `k ≥ 4` has
`M(3, k) - 2 = 3 · 2^k - 4` vertices. With `N(3, k) ≤ M - 2` (`DegreeDiameterCubicDamerell`), the
parity of cubic graphs and the small size of non-regular ones, `N(3, k) ≤ M - 4`.
-/

public section

namespace LeapsInBounds.Proofs.DegreeDiameterCubicJorgensen

open SimpleGraph Finset LeapsInBounds.Proofs.DegreeDiameterMoore
  LeapsInBounds.Proofs.DegreeDiameterCubicReduce LeapsInBounds.Proofs.CubicLayers
  LeapsInBounds.Proofs.CubicDefectTwo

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

/-- `N(3, k) ≤ M - 4` from `N(3, k) ≤ M - 2`, for `k ≥ 4`. -/
theorem upper_M4 (k : ℕ) (hk : 4 ≤ k) (hM2 : DegreeDiameter.UpperBound 3 k (3 * 2 ^ k - 4)) :
    DegreeDiameter.UpperBound 3 k (3 * 2 ^ k - 6) := by
  intro m G hG
  classical
  have hm2 := hM2 m G hG
  obtain ⟨hdeg0, hdiam0⟩ := hG
  have hnc (w : Fin m) : (G.neighborSet w).ncard = G.degree w := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
  have hdeg (w : Fin m) : G.degree w ≤ 3 := (hnc w).symm.le.trans (hdeg0 w)
  have hP : 16 ≤ 2 ^ k := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hPeven : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ']; congr 1; omega
  by_cases hreg : ∀ v, G.degree v = 3
  · have hsum := G.sum_degrees_eq_twice_card_edges
    simp only [hreg, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    have h2' := no_defect_two k hk m G ⟨hdeg0, hdiam0⟩ fun v => (hnc v).trans (hreg v)
    omega
  · push Not at hreg
    obtain ⟨v, hv⟩ := hreg
    have hv2 : G.degree v ≤ 2 := by have := hdeg v; omega
    have huniv : DegreeDiameterMoore.ball G v k = univ := by
      ext w
      simp only [mem_univ, iff_true, DegreeDiameterMoore.mem_ball]
      exact hdiam0 w v
    have := card_ball_le_of_degree_le_two hdeg v hv2 k
    rw [huniv, card_univ, Fintype.card_fin] at this
    have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega

/-! Certificates, one per constant: `M(3, k) - 4 = 3 · 2^k - 6`. -/

theorem upper_3_4 : DegreeDiameter.UpperBound 3 4 42 := by
  simpa using upper_M4 4 le_rfl (by simpa using DegreeDiameterCubicDamerell.upper_3_4)
theorem upper_3_5 : DegreeDiameter.UpperBound 3 5 90 := by
  simpa using upper_M4 5 (by norm_num) (by simpa using DegreeDiameterCubicDamerell.upper_3_5)
theorem upper_3_6 : DegreeDiameter.UpperBound 3 6 186 := by
  simpa using upper_M4 6 (by norm_num) (by simpa using DegreeDiameterCubicDamerell.upper_3_6)
theorem upper_3_7 : DegreeDiameter.UpperBound 3 7 378 := by
  simpa using upper_M4 7 (by norm_num) (by simpa using DegreeDiameterCubicDamerell.upper_3_7)
theorem upper_3_8 : DegreeDiameter.UpperBound 3 8 762 := by
  simpa using upper_M4 8 (by norm_num) (by simpa using DegreeDiameterCubicDamerell.upper_3_8)
theorem upper_3_9 : DegreeDiameter.UpperBound 3 9 1530 := by
  simpa using upper_M4 9 (by norm_num) (by simpa using DegreeDiameterCubicDamerell.upper_3_9)
theorem upper_3_10 : DegreeDiameter.UpperBound 3 10 3066 := by
  simpa using upper_M4 10 (by norm_num) (by simpa using DegreeDiameterCubicDamerell.upper_3_10)

end LeapsInBounds.Proofs.DegreeDiameterCubicJorgensen
