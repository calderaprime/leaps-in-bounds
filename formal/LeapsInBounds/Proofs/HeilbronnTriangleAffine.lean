module

public import LeapsInBounds.Proofs.HeilbronnHull
public import LeapsInBounds.Proofs.HeilbronnCubic
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Data.List.TakeWhile
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Small ears of convex polygons in a triangle, using the area of the polygon

For a strictly convex `h`-gon in the triangle `(0, 0), (1, 0), (0, 1)` write
`b` for a lower bound on its ears (triangles of three consecutive vertices) and
`A` for its area, both as fractions of the triangle's area. The classical bound
is `b h³ ≤ 27` (L. Fejes Tóth's affine-perimeter inequality for curves in a
triangle; D. Trela, *The smallest vertex triangle in a fixed polygon*,
arXiv:2611.33233, for the sharp statement for polygons). It is attained only by
polygons of area about `3/4`. `ear_bound` proves a bound that improves when the
area is larger: for `θ ≥ 0`, `κ > 0` and every `d`,

`b h³ ≤ 3 J (3 + θ (1 + κ² - A + h b (1/4 - a_d)) / (2 κ))²`,

where `J = ∫₀¹ (1 + θ t (1 - t))⁻² dt` and `a_d = (1 - 4⁻ᵈ) / 6`. With `θ = 0`
this is `b h³ ≤ 27`.

Method. At each vertex, join two points of the adjacent edges by the parabola
with the vertex as control point, chosen so that the velocity and acceleration
of every arc have the same determinant `b`. The three side directions of the
triangle cut the tangent directions of this curve into three cones, in each of
which a velocity has two nonnegative coordinates `(α, β)`, with length `α + β`
and slope `t = β / (α + β)`. A pointwise three-term AM-GM bounds `b^(1/3)` by
the length, plus `θ α β / (α + β)`, plus the angle swept, weighted by
`(1 + θ t (1 - t))⁻²`. The length is at most the perimeter `3`, the swept angle
at most `3 J`, and the sum of `α β / (α + β)` is small when the area is large.
All of it is done with a finite polyline (`2ᵈ` chords to each arc, more where
an arc crosses a side direction).
-/

@[expose] public section

namespace LeapsInBounds.Proofs.HeilbronnTriangleAffine

open LeapsInBounds.Proofs.HeilbronnHull
open LeapsInBounds.Proofs.HeilbronnHull.Point2D
open LeapsInBounds.Proofs.HeilbronnCubic

/-! ## The side directions and cone coordinates -/

/-- The direction of side `k` of the unit triangle, counterclockwise, mod 3. -/
noncomputable def side (k : ℕ) : Point2D :=
  if k % 3 = 0 then mk 1 0 else if k % 3 = 1 then mk (-1) 1 else mk 0 (-1)

/-- First coordinate of `u` in the basis `side k`, `side (k + 1)`. -/
noncomputable def al (k : ℕ) (u : Point2D) : ℝ := cross u (side (k + 1))

/-- Second coordinate of `u` in the basis `side k`, `side (k + 1)`. -/
noncomputable def be (k : ℕ) (u : Point2D) : ℝ := cross (side k) u

theorem side_add_three (k : ℕ) : side (k + 3) = side k := by
  unfold side
  rw [show (k + 3) % 3 = k % 3 by omega]

theorem side_cases (k : ℕ) :
    (side k = mk 1 0 ∧ side (k + 1) = mk (-1) 1 ∧ side (k + 2) = mk 0 (-1)) ∨
    (side k = mk (-1) 1 ∧ side (k + 1) = mk 0 (-1) ∧ side (k + 2) = mk 1 0) ∨
    (side k = mk 0 (-1) ∧ side (k + 1) = mk 1 0 ∧ side (k + 2) = mk (-1) 1) := by
  have h : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases h with h | h | h
  · have h1 : (k + 1) % 3 = 1 := by omega
    have h2 : (k + 2) % 3 = 2 := by omega
    left; simp [side, h, h1, h2]
  · have h1 : (k + 1) % 3 = 2 := by omega
    have h2 : (k + 2) % 3 = 0 := by omega
    right; left; simp [side, h, h1, h2]
  · have h1 : (k + 1) % 3 = 0 := by omega
    have h2 : (k + 2) % 3 = 1 := by omega
    right; right; simp [side, h, h1, h2]

theorem cross_side_succ (k : ℕ) : cross (side k) (side (k + 1)) = 1 := by
  rcases side_cases k with ⟨h0, h1, -⟩ | ⟨h0, h1, -⟩ | ⟨h0, h1, -⟩ <;>
    simp [h0, h1, cross]

theorem cross_add_left (u v w : Point2D) : cross (u + v) w = cross u w + cross v w := by
  simp only [cross, x_add, y_add]; ring

theorem cross_add_right (u v w : Point2D) : cross u (v + w) = cross u v + cross u w := by
  simp only [cross, x_add, y_add]; ring

theorem al_add (k : ℕ) (u v : Point2D) : al k (u + v) = al k u + al k v :=
  cross_add_left _ _ _

theorem be_add (k : ℕ) (u v : Point2D) : be k (u + v) = be k u + be k v :=
  cross_add_right _ _ _

theorem al_smul (k : ℕ) (c : ℝ) (u : Point2D) : al k (c • u) = c * al k u :=
  cross_smul_left _ _ _

theorem be_smul (k : ℕ) (c : ℝ) (u : Point2D) : be k (c • u) = c * be k u :=
  cross_smul_right _ _ _

theorem decomp (k : ℕ) (u : Point2D) : u = al k u • side k + be k u • side (k + 1) := by
  unfold al be
  rcases side_cases k with ⟨h0, h1, -⟩ | ⟨h0, h1, -⟩ | ⟨h0, h1, -⟩ <;>
    rw [h0, h1] <;> ext <;> simp [cross]

theorem cross_cone (k : ℕ) (u v : Point2D) :
    cross u v = al k u * be k v - be k u * al k v := by
  unfold al be
  rcases side_cases k with ⟨h0, h1, -⟩ | ⟨h0, h1, -⟩ | ⟨h0, h1, -⟩ <;>
    rw [h0, h1] <;> simp [cross] <;> ring

/-! ## The length whose unit ball is the triangle of the side directions -/

/-- The gauge of the triangle with vertices `(1, 0), (-1, 1), (0, -1)`. -/
noncomputable def gau (u : Point2D) : ℝ :=
  max (u.x + 2 * u.y) (max (-2 * u.x - u.y) (u.x - u.y))

theorem cone_le_gau (k : ℕ) (u : Point2D) : al k u + be k u ≤ gau u := by
  unfold al be gau
  rcases side_cases k with ⟨h0, h1, -⟩ | ⟨h0, h1, -⟩ | ⟨h0, h1, -⟩ <;>
    rw [h0, h1] <;> simp only [cross, x_mk, y_mk, le_max_iff]
  · left; linarith
  · right; left; linarith
  · right; right; linarith

theorem gau_eq {k : ℕ} {u : Point2D} (ha : 0 ≤ al k u) (hb : 0 ≤ be k u) :
    gau u = al k u + be k u := by
  refine le_antisymm ?_ (cone_le_gau k u)
  unfold al be at *
  unfold gau
  rcases side_cases k with ⟨h0, h1, -⟩ | ⟨h0, h1, -⟩ | ⟨h0, h1, -⟩ <;>
    simp only [h0, h1, cross, x_mk, y_mk] at ha hb ⊢ <;>
    refine max_le (by linarith) (max_le (by linarith) (by linarith))

theorem gau_add_le (u v : Point2D) : gau (u + v) ≤ gau u + gau v := by
  have h1 : ∀ w : Point2D, w.x + 2 * w.y ≤ gau w := fun w => le_max_left _ _
  have h2 : ∀ w : Point2D, -2 * w.x - w.y ≤ gau w := fun w =>
    (le_max_left _ _).trans (le_max_right _ _)
  have h3 : ∀ w : Point2D, w.x - w.y ≤ gau w := fun w =>
    (le_max_right _ _).trans (le_max_right _ _)
  refine max_le ?_ (max_le ?_ ?_)
  · simp only [x_add, y_add]; linarith [h1 u, h1 v]
  · simp only [x_add, y_add]; linarith [h2 u, h2 v]
  · simp only [x_add, y_add]; linarith [h3 u, h3 v]

theorem gau_smul {c : ℝ} (hc : 0 ≤ c) (u : Point2D) : gau (c • u) = c * gau u := by
  unfold gau
  rw [mul_max_of_nonneg _ _ hc, mul_max_of_nonneg _ _ hc]
  simp only [x_smul, y_smul]
  ring_nf

/-! ## Slope in a cone -/

/-- The slope `β / (α + β)` of `u` in cone `k`. -/
noncomputable def pos (k : ℕ) (u : Point2D) : ℝ := be k u / (al k u + be k u)

/-- The area weight `α β / (α + β)` of `u` in cone `k`. -/
noncomputable def wgt (k : ℕ) (u : Point2D) : ℝ := al k u * be k u / (al k u + be k u)

theorem pos_mem {k : ℕ} {u : Point2D} (ha : 0 ≤ al k u) (hb : 0 ≤ be k u)
    (hg : 0 < al k u + be k u) : 0 ≤ pos k u ∧ pos k u ≤ 1 := by
  unfold pos
  refine ⟨div_nonneg hb hg.le, ?_⟩
  rw [div_le_one hg]; linarith

theorem pos_smul {k : ℕ} {c : ℝ} (hc : c ≠ 0) (u : Point2D) : pos k (c • u) = pos k u := by
  unfold pos
  rw [al_smul, be_smul, ← mul_add, mul_div_mul_left _ _ hc]

theorem wgt_nonneg {k : ℕ} {u : Point2D} (ha : 0 ≤ al k u) (hb : 0 ≤ be k u) :
    0 ≤ wgt k u :=
  div_nonneg (mul_nonneg ha hb) (add_nonneg ha hb)

/-- `pos` increases with the angle: the difference has the sign of the cross product. -/
theorem pos_sub_pos {k : ℕ} {u v : Point2D} (hu : 0 < al k u + be k u)
    (hv : 0 < al k v + be k v) :
    pos k v - pos k u = cross u v / ((al k u + be k u) * (al k v + be k v)) := by
  unfold pos
  rw [div_sub_div _ _ hv.ne' hu.ne', cross_cone k u v]
  congr 1 <;> ring

theorem pos_le_of_cross {k : ℕ} {u v : Point2D} (hu : 0 < al k u + be k u)
    (hv : 0 < al k v + be k v) (h : 0 ≤ cross u v) : pos k u ≤ pos k v := by
  have := pos_sub_pos hu hv
  have h2 : 0 ≤ cross u v / ((al k u + be k u) * (al k v + be k v)) :=
    div_nonneg h (mul_pos hu hv).le
  linarith

theorem cross_nonneg_of_pos_le {k : ℕ} {u v : Point2D} (hau : 0 ≤ al k u) (hbu : 0 ≤ be k u)
    (hav : 0 ≤ al k v) (hbv : 0 ≤ be k v)
    (h : 0 < al k u + be k u → 0 < al k v + be k v → pos k u ≤ pos k v) : 0 ≤ cross u v := by
  rcases (add_nonneg hau hbu).lt_or_eq with hu | hu
  swap
  · have h1 : al k u = 0 := by linarith
    have h2 : be k u = 0 := by linarith
    rw [cross_cone k, h1, h2]; simp
  rcases (add_nonneg hav hbv).lt_or_eq with hv | hv
  swap
  · have h1 : al k v = 0 := by linarith
    have h2 : be k v = 0 := by linarith
    rw [cross_cone k, h1, h2]; simp
  have h1 := h hu hv
  have h2 := pos_sub_pos hu hv
  have h3 : 0 ≤ cross u v / ((al k u + be k u) * (al k v + be k v)) := by linarith
  have h4 := mul_nonneg h3 (mul_pos hu hv).le
  rwa [div_mul_cancel₀ _ (mul_pos hu hv).ne'] at h4

/-! ## The weight of the swept angle -/

/-- The weight `(1 + θ t (1 - t))⁻²` of the swept angle at slope `t`, continued
continuously outside `[0, 1]`. -/
noncomputable def vv (θ t : ℝ) : ℝ := ((1 + max θ 0 * max (t * (1 - t)) 0) ^ 2)⁻¹

/-- The antiderivative of `vv`. -/
noncomputable def VV (θ t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, vv θ s

theorem one_le_den (θ t : ℝ) : 1 ≤ 1 + max θ 0 * max (t * (1 - t)) 0 := by
  have := mul_nonneg (le_max_right θ 0) (le_max_right (t * (1 - t)) 0)
  linarith

theorem continuous_vv (θ : ℝ) : Continuous (vv θ) := by
  have h : Continuous fun t : ℝ => (1 + max θ 0 * max (t * (1 - t)) 0) ^ 2 := by fun_prop
  exact h.inv₀ fun t => pow_ne_zero 2 (lt_of_lt_of_le one_pos (one_le_den θ t)).ne'

theorem vv_pos (θ t : ℝ) : 0 < vv θ t :=
  inv_pos.mpr (pow_pos (lt_of_lt_of_le one_pos (one_le_den θ t)) 2)

theorem vv_eq {θ t : ℝ} (hθ : 0 ≤ θ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    vv θ t * (1 + θ * (t * (1 - t))) ^ 2 = 1 := by
  have hu : 0 ≤ t * (1 - t) := mul_nonneg h0 (by linarith)
  have hd : (0 : ℝ) < 1 + θ * (t * (1 - t)) := by
    have := mul_nonneg hθ hu
    linarith
  unfold vv
  rw [max_eq_left hθ, max_eq_left hu]
  exact inv_mul_cancel₀ (pow_pos hd 2).ne'

theorem hasDerivAt_VV (θ t : ℝ) : HasDerivAt (VV θ) (vv θ t) t :=
  intervalIntegral.integral_hasDerivAt_right
    ((continuous_vv θ).intervalIntegrable _ _)
    (continuous_vv θ).stronglyMeasurable.stronglyMeasurableAtFilter
    (continuous_vv θ).continuousAt

theorem VV_zero (θ : ℝ) : VV θ 0 = 0 := by simp [VV]

theorem monotone_VV (θ : ℝ) : Monotone (VV θ) :=
  monotone_of_hasDerivAt_nonneg (hasDerivAt_VV θ) fun t => (vv_pos θ t).le

/-- An upper bound for `VV` over a step: the weight is at most what it is for the
chord of `t (1 - t)`, whose integral is rational. -/
theorem VV_step {θ a b : ℝ} (hθ : 0 ≤ θ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    VV θ b ≤ VV θ a + (b - a) / ((1 + θ * (a * (1 - a))) * (1 + θ * (b * (1 - b)))) := by
  set L : ℝ → ℝ := fun s => a * (1 - a) + (s - a) * (1 - a - b) with hL
  set Da : ℝ := 1 + θ * (a * (1 - a)) with hDa
  have hLa : L a = a * (1 - a) := by simp only [hL]; ring
  have hLb : L b = b * (1 - b) := by simp only [hL]; ring
  have hL0 : ∀ s ∈ Set.Icc a b, 0 ≤ L s ∧ L s ≤ s * (1 - s) := by
    intro s hs
    have h1 : 0 ≤ (s - a) * (b - s) :=
      mul_nonneg (by linarith [hs.1]) (by linarith [hs.2])
    have h2 : s * (1 - s) - L s = (s - a) * (b - s) := by simp only [hL]; ring
    refine ⟨?_, by linarith⟩
    rcases hab.lt_or_eq with h | h
    · have e : L s * (b - a) = (b - s) * (a * (1 - a)) + (s - a) * (b * (1 - b)) := by
        simp only [hL]; ring
      have h3 : 0 ≤ L s * (b - a) := by
        rw [e]
        exact add_nonneg
          (mul_nonneg (by linarith [hs.2]) (mul_nonneg ha (by linarith)))
          (mul_nonneg (by linarith [hs.1]) (mul_nonneg (by linarith) (by linarith)))
      exact nonneg_of_mul_nonneg_left h3 (by linarith)
    · have : s = a := le_antisymm (by rw [h]; exact hs.2) hs.1
      rw [this, hLa]
      exact mul_nonneg ha (by linarith)
  have hDa0 : 0 < Da := by
    have := mul_nonneg hθ (mul_nonneg ha (show 0 ≤ 1 - a by linarith))
    rw [hDa]; linarith
  have hden : ∀ s ∈ Set.Icc a b, 0 < 1 + θ * L s := by
    intro s hs
    have := mul_nonneg hθ (hL0 s hs).1
    linarith
  set F : ℝ → ℝ := fun s => (s - a) / (Da * (1 + θ * L s)) - VV θ s with hF
  have hderiv : ∀ s ∈ Set.Icc a b,
      HasDerivAt F (((1 + θ * L s) ^ 2)⁻¹ - vv θ s) s := by
    intro s hs
    have hd := (hden s hs).ne'
    have h1 : HasDerivAt (fun s : ℝ => s - a) 1 s := (hasDerivAt_id s).sub_const a
    have h2 : HasDerivAt L (1 - a - b) s := by
      refine (((h1.mul_const (1 - a - b)).const_add (a * (1 - a)))).congr_deriv ?_
      ring
    have h3 : HasDerivAt (fun s => Da * (1 + θ * L s)) (Da * (θ * (1 - a - b))) s :=
      ((h2.const_mul θ).const_add 1).const_mul Da
    have h4 := (h1.div h3 (mul_ne_zero hDa0.ne' hd)).sub (hasDerivAt_VV θ s)
    refine h4.congr_deriv ?_
    have e : 1 * (Da * (1 + θ * L s)) - (s - a) * (Da * (θ * (1 - a - b))) = Da * Da := by
      rw [hDa]; simp only [hL]; ring
    rw [e]
    have := hDa0.ne'
    field_simp
  have hnonneg : ∀ s ∈ Set.Icc a b, 0 ≤ ((1 + θ * L s) ^ 2)⁻¹ - vv θ s := by
    intro s hs
    have hu : 0 ≤ s * (1 - s) := (hL0 s hs).1.trans (hL0 s hs).2
    have h1 : 1 + θ * L s ≤ 1 + θ * (s * (1 - s)) := by
      have := mul_le_mul_of_nonneg_left (hL0 s hs).2 hθ
      linarith
    have h2 : vv θ s = ((1 + θ * (s * (1 - s))) ^ 2)⁻¹ := by
      unfold vv; rw [max_eq_left hθ, max_eq_left hu]
    rw [h2, sub_nonneg]
    exact inv_anti₀ (pow_pos (hden s hs) 2) (pow_le_pow_left₀ (hden s hs).le h1 2)
  have hmono : MonotoneOn F (Set.Icc a b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun s => ((1 + θ * L s) ^ 2)⁻¹ - vv θ s) (convex_Icc a b)
      (fun s hs => (hderiv s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hderiv s (interior_subset hs)).hasDerivWithinAt)
      fun s hs => hnonneg s (interior_subset hs)
  have h := hmono (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
  have e1 : F a = -VV θ a := by simp [hF]
  have e2 : F b = (b - a) / (Da * (1 + θ * (b * (1 - b)))) - VV θ b := by
    simp only [hF]; rw [hLb]
  rw [e1, e2] at h
  linarith

/-! ## The inequality for one piece of the curve -/

set_option maxHeartbeats 1000000 in
/-- AM-GM on one piece of the curve: velocity goes linearly from `(α1, β1)` to
`(α2, β2)` in time `τ`, with constant determinant `m³`. -/
theorem piece_ineq {θ lam m τ α1 β1 α2 β2 : ℝ} (hθ : 0 ≤ θ)
    (hlam : 0 < lam) (hm : 0 < m) (hτ : 0 ≤ τ)
    (ha1 : 0 ≤ α1) (hb1 : 0 ≤ β1) (ha2 : 0 ≤ α2) (hb2 : 0 ≤ β2)
    (hg1 : 0 < α1 + β1) (hg2 : 0 < α2 + β2) (hc : α1 * β2 - β1 * α2 = m ^ 3 * τ) :
    3 * m * τ ≤
      2 * lam * (τ * ((α1 + α2) / 2 + (β1 + β2) / 2) +
          θ * (τ * ((α1 + α2) / 2 * ((β1 + β2) / 2) / ((α1 + α2) / 2 + (β1 + β2) / 2)))) +
        (VV θ (β2 / (α2 + β2)) - VV θ (β1 / (α1 + β1))) / lam ^ 2 := by
  obtain ⟨A, hA⟩ : ∃ A, A = (α1 + α2) / 2 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = (β1 + β2) / 2 := ⟨_, rfl⟩
  rw [← hA, ← hB]
  have hA0 : 0 ≤ A := by rw [hA]; linarith
  have hB0 : 0 ≤ B := by rw [hB]; linarith
  have hAB : 0 < A + B := by rw [hA, hB]; linarith
  have hAB' : A + B ≠ 0 := hAB.ne'
  set a : ℝ → ℝ := fun s => α1 + s * (α2 - α1) with ha
  set b : ℝ → ℝ := fun s => β1 + s * (β2 - β1) with hb
  set L0 : ℝ := (B ^ 2 * α1 + A ^ 2 * β1) / (A + B) ^ 2 with hL0
  set L1 : ℝ := (B ^ 2 * α2 + A ^ 2 * β2) / (A + B) ^ 2 with hL1
  set Φ : ℝ → ℝ := fun s =>
    2 * lam * τ * ((α1 + β1) * s + ((α2 + β2) - (α1 + β1)) * (s ^ 2 / 2) +
        θ * (L0 * s + (L1 - L0) * (s ^ 2 / 2))) +
      VV θ (b s / (a s + b s)) / lam ^ 2 - 3 * m * τ * s with hΦ
  have hg : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < a s + b s := by
    intro s hs
    have e : a s + b s = (1 - s) * (α1 + β1) + s * (α2 + β2) := by simp only [ha, hb]; ring
    rw [e]
    rcases hs.2.lt_or_eq with h | h
    · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) hg1) (mul_nonneg hs.1 hg2.le)
    · rw [h]; simpa using hg2
  have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Φ
      (2 * lam * τ * ((a s + b s) + θ * (L0 + (L1 - L0) * s)) +
        vv θ (b s / (a s + b s)) * (m ^ 3 * τ / (a s + b s) ^ 2) / lam ^ 2 -
        3 * m * τ) s := by
    intro s hs
    have hid : HasDerivAt (fun s : ℝ => s) 1 s := hasDerivAt_id s
    have hsq : HasDerivAt (fun s : ℝ => s ^ 2 / 2) s s := by
      refine ((hasDerivAt_pow 2 s).div_const 2).congr_deriv ?_
      push_cast; ring
    have hda : HasDerivAt a (α2 - α1) s := by
      refine ((hid.mul_const (α2 - α1)).const_add α1).congr_deriv ?_
      ring
    have hdb : HasDerivAt b (β2 - β1) s := by
      refine ((hid.mul_const (β2 - β1)).const_add β1).congr_deriv ?_
      ring
    have hgs := (hg s hs).ne'
    have hdt : HasDerivAt (fun s => b s / (a s + b s)) (m ^ 3 * τ / (a s + b s) ^ 2) s := by
      refine (hdb.div (hda.add hdb) hgs).congr_deriv ?_
      have e : (β2 - β1) * (a s + b s) - b s * (α2 - α1 + (β2 - β1)) = m ^ 3 * τ := by
        rw [← hc]; simp only [ha, hb]; ring
      simp only [Pi.add_apply]
      rw [e]
    have hV := (hasDerivAt_VV θ (b s / (a s + b s))).comp s hdt
    have h1 := (((hid.const_mul (α1 + β1)).add (hsq.const_mul ((α2 + β2) - (α1 + β1)))).add
      (((hid.const_mul L0).add (hsq.const_mul (L1 - L0))).const_mul θ)).const_mul (2 * lam * τ)
    have h2 := (h1.add (hV.div_const (lam ^ 2))).sub (hid.const_mul (3 * m * τ))
    refine h2.congr_deriv ?_
    simp only [ha, hb]
    ring
  have hnonneg : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ 2 * lam * τ * ((a s + b s) + θ * (L0 + (L1 - L0) * s)) +
        vv θ (b s / (a s + b s)) * (m ^ 3 * τ / (a s + b s) ^ 2) / lam ^ 2 -
        3 * m * τ := by
    intro s hs
    have has : 0 ≤ a s := by
      have e : a s = (1 - s) * α1 + s * α2 := by simp only [ha]; ring
      rw [e]; exact add_nonneg (mul_nonneg (by linarith [hs.2]) ha1) (mul_nonneg hs.1 ha2)
    have hbs : 0 ≤ b s := by
      have e : b s = (1 - s) * β1 + s * β2 := by simp only [hb]; ring
      rw [e]; exact add_nonneg (mul_nonneg (by linarith [hs.2]) hb1) (mul_nonneg hs.1 hb2)
    have hgs := hg s hs
    set g := a s + b s with hgdef
    set t := b s / g with ht
    have ht0 : 0 ≤ t := div_nonneg hbs hgs.le
    have ht1 : t ≤ 1 := by rw [ht, div_le_one hgs]; linarith
    have hv := vv_pos θ t
    have hu0 : 0 ≤ t * (1 - t) := mul_nonneg ht0 (by linarith)
    have hH : 1 ≤ vv θ t * (1 + θ * (t * (1 - t))) ^ 2 := (vv_eq hθ ht0 ht1).ge
    set L := L0 + (L1 - L0) * s with hL
    have hLe : L = (B ^ 2 * a s + A ^ 2 * b s) / (A + B) ^ 2 := by
      simp only [hL, hL0, hL1, ha, hb]; ring
    have hgu : g * (t * (1 - t)) = a s * b s / g := by
      have e1 : 1 - t = a s / g := by
        rw [ht, eq_div_iff hgs.ne', sub_mul, one_mul, div_mul_cancel₀ _ hgs.ne', hgdef]; ring
      rw [e1, ht]
      field_simp
    have htan : g * (t * (1 - t)) ≤ L := by
      rw [hgu, hLe, div_le_div_iff₀ hgs (pow_pos hAB 2), hgdef]
      have e : (B ^ 2 * a s + A ^ 2 * b s) * (a s + b s) - a s * b s * (A + B) ^ 2 =
          (B * a s - A * b s) ^ 2 := by ring
      linarith only [e, sq_nonneg (B * a s - A * b s)]
    set X := lam * (g + θ * L) with hX
    set Y := vv θ t * m ^ 3 / (g ^ 2 * lam ^ 2) with hY
    have hX1 : lam * g * (1 + θ * (t * (1 - t))) ≤ X := by
      have := mul_le_mul_of_nonneg_left htan hθ
      have := mul_le_mul_of_nonneg_left
        (show g + θ * (g * (t * (1 - t))) ≤ g + θ * L by linarith) hlam.le
      rw [hX]; linarith
    have hX0 : 0 ≤ lam * g * (1 + θ * (t * (1 - t))) := by
      have := mul_nonneg hθ hu0
      exact mul_nonneg (mul_pos hlam hgs).le (by linarith)
    have hXnn : 0 ≤ X := hX0.trans hX1
    have hYnn : 0 ≤ Y := by
      rw [hY]; exact div_nonneg (mul_nonneg hv.le (pow_nonneg hm.le 3)) (by positivity)
    have hprod : m ^ 3 ≤ X * X * Y := by
      have h1 : (lam * g * (1 + θ * (t * (1 - t)))) ^ 2 * Y ≤ X ^ 2 * Y :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hX0 hX1 2) hYnn
      have h2 : (lam * g * (1 + θ * (t * (1 - t)))) ^ 2 * Y =
          m ^ 3 * (vv θ t * (1 + θ * (t * (1 - t))) ^ 2) := by
        rw [hY]
        have := hgs.ne'
        have := hlam.ne'
        field_simp
      have h3 : m ^ 3 * 1 ≤ m ^ 3 * (vv θ t * (1 + θ * (t * (1 - t))) ^ 2) :=
        mul_le_mul_of_nonneg_left hH (pow_nonneg hm.le 3)
      calc m ^ 3 = m ^ 3 * 1 := (mul_one _).symm
        _ ≤ m ^ 3 * (vv θ t * (1 + θ * (t * (1 - t))) ^ 2) := h3
        _ = (lam * g * (1 + θ * (t * (1 - t)))) ^ 2 * Y := h2.symm
        _ ≤ X ^ 2 * Y := h1
        _ = X * X * Y := by rw [sq]
    have hamgm : 3 * m ≤ X + X + Y := by
      have h1 := mul_three_le_cube_div_27 hXnn hXnn hYnn
      have h2 : (3 * m) ^ 3 ≤ (X + X + Y) ^ 3 := by
        have : (3 * m) ^ 3 = 27 * m ^ 3 := by ring
        rw [this]; linarith only [h1, hprod]
      exact le_of_pow_le_pow_left₀ three_ne_zero (by linarith only [hXnn, hYnn]) h2
    have e : 2 * lam * τ * (g + θ * L) + vv θ t * (m ^ 3 * τ / g ^ 2) / lam ^ 2 -
        3 * m * τ = τ * (X + X + Y - 3 * m) := by
      rw [hX, hY]
      have := hgs.ne'
      have := hlam.ne'
      field_simp
      ring
    rw [e]
    exact mul_nonneg hτ (by linarith only [hamgm])
  have hmono : MonotoneOn Φ (Set.Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun s => 2 * lam * τ * ((a s + b s) + θ * (L0 + (L1 - L0) * s)) +
        vv θ (b s / (a s + b s)) * (m ^ 3 * τ / (a s + b s) ^ 2) / lam ^ 2 - 3 * m * τ)
      (convex_Icc 0 1) (fun s hs => (hderiv s hs).continuousAt.continuousWithinAt)
      (fun s hs => ?_) fun s hs => ?_
    · exact (hderiv s (interior_subset hs)).hasDerivWithinAt
    · exact hnonneg s (interior_subset hs)
  have h01 := hmono (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    zero_le_one
  have hmid : (L0 + L1) / 2 = A * B / (A + B) := by
    have e : (L0 + L1) / 2 = (B ^ 2 * A + A ^ 2 * B) / (A + B) ^ 2 := by
      rw [hL0, hL1, hA, hB]; ring
    rw [e]
    field_simp
    ring
  have e0 : Φ 0 = VV θ (β1 / (α1 + β1)) / lam ^ 2 := by
    simp only [hΦ, ha, hb]
    ring_nf
  have e1 : Φ 1 = 2 * lam * (τ * (A + B) + θ * (τ * (A * B / (A + B)))) +
      VV θ (β2 / (α2 + β2)) / lam ^ 2 - 3 * m * τ := by
    rw [← hmid]
    have hb1' : b 1 = β2 := by simp only [hb]; ring
    have ha1' : a 1 = α2 := by simp only [ha]; ring
    simp only [hΦ]
    rw [hb1', ha1', hA, hB]
    ring
  rw [e0, e1] at h01
  rw [sub_div]
  linarith

/-! ## Areas of polylines and pieces of the curve -/

/-- Twice the area enclosed by the polyline with these edge vectors and its chord. -/
noncomputable def area : List Point2D → ℝ
  | [] => 0
  | v :: l => cross v l.sum + area l

theorem area_append (l1 l2 : List Point2D) :
    area (l1 ++ l2) = area l1 + area l2 + cross l1.sum l2.sum := by
  induction l1 with
  | nil => simp [area]
  | cons a t ih =>
    simp only [List.cons_append, area, List.sum_append, List.sum_cons, ih, cross_add_right,
      cross_add_left]
    ring

/-- A chord or a straight segment of the curve: its cone, its vector, the range
of its directions (`cone + slope`) and the time it takes. -/
structure Piece where
  k : ℕ
  f : Point2D
  lo : ℝ
  hi : ℝ
  τ : ℝ

/-- What is true of every piece. -/
structure Good (θ lam m : ℝ) (p : Piece) : Prop where
  al_nonneg : 0 ≤ al p.k p.f
  be_nonneg : 0 ≤ be p.k p.f
  k_le : (p.k : ℝ) ≤ p.lo
  lo_le : p.lo ≤ p.hi
  hi_le : p.hi ≤ p.k + 1
  ang : 0 < al p.k p.f + be p.k p.f → p.lo ≤ p.k + pos p.k p.f ∧ p.k + pos p.k p.f ≤ p.hi
  ineq : 3 * m * p.τ ≤ 2 * lam * ((al p.k p.f + be p.k p.f) + θ * wgt p.k p.f) +
    (VV θ (p.hi - p.k) - VV θ (p.lo - p.k)) / lam ^ 2

/-- A run of pieces from cone `k` to cone `K`. -/
structure Run (θ lam m : ℝ) (l : List Piece) (k K : ℕ) (lo hi τ : ℝ) (s : Point2D)
    (G : ℝ) : Prop where
  good : ∀ x ∈ l, Good θ lam m x
  range : ∀ x ∈ l, k ≤ x.k ∧ x.k ≤ K ∧ lo ≤ x.lo ∧ x.hi ≤ hi
  sorted : l.Pairwise fun x y => x.hi ≤ y.lo ∧ x.k ≤ y.k
  sum : (l.map Piece.f).sum = s
  time : (l.map Piece.τ).sum = τ
  perim : (l.map fun x => al x.k x.f + be x.k x.f).sum ≤ G

theorem Run.append {θ lam m : ℝ} {l1 l2 : List Piece} {k K1 k2 K : ℕ}
    {lo mid hi τ1 τ2 : ℝ} {s1 s2 : Point2D} {G1 G2 : ℝ}
    (h1 : Run θ lam m l1 k K1 lo mid τ1 s1 G1)
    (h2 : Run θ lam m l2 k2 K mid hi τ2 s2 G2)
    (hK : K1 ≤ k2) (hk : k ≤ k2) (hKK : K1 ≤ K) (hlo : lo ≤ mid) (hhi : mid ≤ hi) :
    Run θ lam m (l1 ++ l2) k K lo hi (τ1 + τ2) (s1 + s2) (G1 + G2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact h1.good x h
    · exact h2.good x h
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · obtain ⟨a, b, c, d⟩ := h1.range x h
      exact ⟨a, b.trans hKK, c, d.trans hhi⟩
    · obtain ⟨a, b, c, d⟩ := h2.range x h
      exact ⟨hk.trans a, b, hlo.trans c, d⟩
  · refine List.pairwise_append.mpr ⟨h1.sorted, h2.sorted, fun x hx y hy => ?_⟩
    obtain ⟨-, b, -, d⟩ := h1.range x hx
    obtain ⟨a', -, c', -⟩ := h2.range y hy
    exact ⟨d.trans c', (b.trans hK).trans a'⟩
  · rw [List.map_append, List.sum_append, h1.sum, h2.sum]
  · rw [List.map_append, List.sum_append, h1.time, h2.time]
  · rw [List.map_append, List.sum_append]; exact add_le_add h1.perim h2.perim

/-! ## One parabolic arc as a polyline -/

/-- The chord of a part of an arc with velocity going from `p` to `q` in time `τ`. -/
noncomputable def seg (k : ℕ) (p q : Point2D) (τ : ℝ) : Piece :=
  ⟨k, (τ / 2) • (p + q), k + pos k p, k + pos k q, τ⟩

/-- `2ᵈ` chords of a part of an arc lying in cone `k`. -/
noncomputable def refine (k : ℕ) : ℕ → Point2D → Point2D → ℝ → List Piece
  | 0, p, q, τ => [seg k p q τ]
  | d + 1, p, q, τ =>
    refine k d p ((1 / 2 : ℝ) • (p + q)) (τ / 2) ++ refine k d ((1 / 2 : ℝ) • (p + q)) q (τ / 2)

/-- A part of an arc, cut where its velocity crosses a side direction. -/
noncomputable def split (d : ℕ) : ℕ → ℕ → Point2D → Point2D → ℝ → List Piece
  | 0, k, p, q, τ => refine k d p q τ
  | n + 1, k, p, q, τ =>
    if 0 ≤ al k q then refine k d p q τ
    else
      refine k d p (p + (al k p / (al k p - al k q)) • (q - p))
          (τ * (al k p / (al k p - al k q))) ++
        split d n (k + 1) (p + (al k p / (al k p - al k q)) • (q - p)) q
          (τ * (1 - al k p / (al k p - al k q)))

/-- The area that `2ᵈ` chords enclose, in units of the determinant. -/
noncomputable def areaCoef : ℕ → ℝ
  | 0 => 0
  | d + 1 => areaCoef d / 4 + 1 / 8

theorem areaCoef_eq (d : ℕ) : areaCoef d = (1 - (1 / 4) ^ d) / 6 := by
  induction d with
  | zero => simp [areaCoef]
  | succ d ih => rw [areaCoef, ih, pow_succ]; ring

theorem areaCoef_le (d : ℕ) : areaCoef d ≤ 1 / 6 := by
  rw [areaCoef_eq]
  have : (0 : ℝ) ≤ (1 / 4) ^ d := by positivity
  linarith

theorem seg_run {θ lam m τ : ℝ} (hθ : 0 ≤ θ)
    (hlam : 0 < lam) (hm : 0 < m) {k : ℕ} {p q : Point2D}
    (hpa : 0 ≤ al k p) (hpb : 0 ≤ be k p) (hp : 0 < al k p + be k p)
    (hqa : 0 ≤ al k q) (hqb : 0 ≤ be k q) (hq : 0 < al k q + be k q)
    (hτ : 0 ≤ τ) (hc : cross p q = m ^ 3 * τ) :
    Run θ lam m [seg k p q τ] k k (k + pos k p) (k + pos k q) τ ((τ / 2) • (p + q))
      (τ * (gau p + gau q) / 2) := by
  have ha : al k ((τ / 2) • (p + q)) = τ * ((al k p + al k q) / 2) := by
    rw [al_smul, al_add]; ring
  have hb : be k ((τ / 2) • (p + q)) = τ * ((be k p + be k q) / 2) := by
    rw [be_smul, be_add]; ring
  have hpq : pos k p ≤ pos k q :=
    pos_le_of_cross hp hq (by rw [hc]; exact mul_nonneg (pow_nonneg hm.le 3) hτ)
  have hp01 := pos_mem hpa hpb hp
  have hq01 := pos_mem hqa hqb hq
  have hsa : 0 ≤ al k ((τ / 2) • (p + q)) := by
    rw [ha]; exact mul_nonneg hτ (by linarith)
  have hsb : 0 ≤ be k ((τ / 2) • (p + q)) := by
    rw [hb]; exact mul_nonneg hτ (by linarith)
  have hgood : Good θ lam m (seg k p q τ) := by
    refine ⟨hsa, hsb, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [seg]; linarith [hp01.1]
    · simp only [seg]; linarith
    · simp only [seg]; linarith [hq01.2]
    · intro hpos
      simp only [seg] at hpos ⊢
      have hτ0 : 0 < τ := by
        rcases hτ.lt_or_eq with h | h
        · exact h
        · rw [ha, hb, ← h] at hpos; simp at hpos
      have hs : 0 < al k (p + q) + be k (p + q) := by rw [al_add, be_add]; linarith
      have e : pos k ((τ / 2) • (p + q)) = pos k (p + q) :=
        pos_smul (by positivity) _
      have c1' : cross p (p + q) = cross p q := by rw [cross_add_right, cross_self, zero_add]
      have c2' : cross (p + q) q = cross p q := by rw [cross_add_left, cross_self, add_zero]
      have hcn : 0 ≤ cross p q := by rw [hc]; exact mul_nonneg (pow_nonneg hm.le 3) hτ
      have h1 := pos_le_of_cross hp hs (by rw [c1']; exact hcn)
      have h2 := pos_le_of_cross hs hq (by rw [c2']; exact hcn)
      rw [e]
      exact ⟨by linarith, by linarith⟩
    · simp only [seg]
      have e1 : (k : ℝ) + pos k q - k = pos k q := by ring
      have e2 : (k : ℝ) + pos k p - k = pos k p := by ring
      have ew : wgt k ((τ / 2) • (p + q)) =
          τ * ((al k p + al k q) / 2 * ((be k p + be k q) / 2) /
            ((al k p + al k q) / 2 + (be k p + be k q) / 2)) := by
        unfold wgt
        rw [ha, hb]
        rcases hτ.lt_or_eq with h | h
        · have h1 : 0 < (al k p + al k q) / 2 + (be k p + be k q) / 2 := by linarith
          have h2 := h.ne'
          have h3 := h1.ne'
          rw [← mul_add]
          field_simp
        · rw [← h]; simp
      have hcr : al k p * be k q - be k p * al k q = m ^ 3 * τ := by
        rw [← cross_cone k p q]; exact hc
      have h := piece_ineq hθ hlam hm hτ hpa hpb hqa hqb hp hq hcr
      rw [e1, e2, ew, ha, hb]
      unfold pos
      rw [← mul_add]
      exact h
  refine ⟨?_, ?_, List.pairwise_singleton _ _, by simp [seg], by simp [seg], ?_⟩
  · intro x hx
    rw [List.mem_singleton.mp hx]
    exact hgood
  · intro x hx
    rw [List.mem_singleton.mp hx]
    exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, seg]
    have h1 := cone_le_gau k ((τ / 2) • (p + q))
    rw [gau_smul (by linarith)] at h1
    have h2 := mul_le_mul_of_nonneg_left (gau_add_le p q) (show (0 : ℝ) ≤ τ / 2 by linarith)
    linarith

theorem cross_half (p q : Point2D) :
    cross p ((1 / 2 : ℝ) • (p + q)) = cross p q / 2 ∧
      cross ((1 / 2 : ℝ) • (p + q)) q = cross p q / 2 := by
  constructor
  · rw [cross_smul_right, cross_add_right, cross_self]; ring
  · rw [cross_smul_left, cross_add_left, cross_self]; ring

theorem cross_chords (p q m : Point2D) (s t : ℝ)
    (hpm : cross p m = s * cross p q) (hmq : cross m q = (1 - s) * cross p q) :
    cross ((t * s / 2) • (p + m)) ((t * (1 - s) / 2) • (m + q)) =
      t ^ 2 * s * (1 - s) / 2 * cross p q := by
  rw [cross_smul_left, cross_smul_right, cross_add_left, cross_add_right, cross_add_right,
    cross_self, hpm, hmq]
  ring

theorem refine_run {θ lam m : ℝ} (hθ : 0 ≤ θ)
    (hlam : 0 < lam) (hm : 0 < m) (k d : ℕ) {p q : Point2D} {τ : ℝ}
    (hpa : 0 ≤ al k p) (hpb : 0 ≤ be k p) (hp : 0 < al k p + be k p)
    (hqa : 0 ≤ al k q) (hqb : 0 ≤ be k q) (hq : 0 < al k q + be k q)
    (hτ : 0 ≤ τ) (hc : cross p q = m ^ 3 * τ) :
    Run θ lam m (refine k d p q τ) k k (k + pos k p) (k + pos k q) τ ((τ / 2) • (p + q))
        (τ * (gau p + gau q) / 2) ∧
      m ^ 3 * τ ^ 3 * areaCoef d ≤ area ((refine k d p q τ).map Piece.f) := by
  induction d generalizing p q τ with
  | zero =>
    refine ⟨seg_run hθ hlam hm hpa hpb hp hqa hqb hq hτ hc, ?_⟩
    simp [refine, areaCoef, area]
  | succ d ih =>
    set mid := (1 / 2 : ℝ) • (p + q) with hmid
    have hma : al k mid = (al k p + al k q) / 2 := by rw [hmid, al_smul, al_add]; ring
    have hmb : be k mid = (be k p + be k q) / 2 := by rw [hmid, be_smul, be_add]; ring
    have hma0 : 0 ≤ al k mid := by rw [hma]; linarith
    have hmb0 : 0 ≤ be k mid := by rw [hmb]; linarith
    have hm0 : 0 < al k mid + be k mid := by rw [hma, hmb]; linarith
    have hτ2 : 0 ≤ τ / 2 := by linarith
    have hc1 : cross p mid = m ^ 3 * (τ / 2) := by
      rw [hmid, (cross_half p q).1, hc]; ring
    have hc2 : cross mid q = m ^ 3 * (τ / 2) := by
      rw [hmid, (cross_half p q).2, hc]; ring
    obtain ⟨r1, a1⟩ := ih hpa hpb hp hma0 hmb0 hm0 hτ2 hc1
    obtain ⟨r2, a2⟩ := ih hma0 hmb0 hm0 hqa hqb hq hτ2 hc2
    have e : refine k (d + 1) p q τ = refine k d p mid (τ / 2) ++ refine k d mid q (τ / 2) := rfl
    have hcn : 0 ≤ m ^ 3 * (τ / 2) := mul_nonneg (pow_nonneg hm.le 3) hτ2
    have h1 : pos k p ≤ pos k mid := pos_le_of_cross hp hm0 (by rw [hc1]; exact hcn)
    have h2 : pos k mid ≤ pos k q := pos_le_of_cross hm0 hq (by rw [hc2]; exact hcn)
    have r := r1.append r2 le_rfl le_rfl le_rfl (by linarith) (by linarith)
    have es : (τ / 2 / 2) • (p + mid) + (τ / 2 / 2) • (mid + q) = (τ / 2) • (p + q) := by
      rw [hmid]; ext <;> simp <;> ring
    have eτ : τ / 2 + τ / 2 = τ := by ring
    rw [e]
    constructor
    · refine ⟨r.good, r.range, r.sorted, r.sum.trans es, r.time.trans eτ, r.perim.trans ?_⟩
      have h3 : gau mid ≤ (gau p + gau q) / 2 := by
        rw [hmid, gau_smul (by norm_num)]
        linarith [gau_add_le p q]
      have h4 := mul_le_mul_of_nonneg_left h3 hτ
      linarith
    · rw [List.map_append, area_append, r1.sum, r2.sum]
      have h3 := cross_chords p q mid (1 / 2) τ
        (by rw [hmid, (cross_half p q).1]; ring) (by rw [hmid, (cross_half p q).2]; ring)
      have e3 : (τ / 2 / 2) • (p + mid) = (τ * (1 / 2) / 2) • (p + mid) := by
        congr 1; ring
      have e4 : (τ / 2 / 2) • (mid + q) = (τ * (1 - 1 / 2) / 2) • (mid + q) := by
        congr 1; ring
      rw [e3, e4, h3, hc]
      have e5 : m ^ 3 * τ ^ 3 * areaCoef (d + 1) =
          m ^ 3 * (τ / 2) ^ 3 * areaCoef d + m ^ 3 * (τ / 2) ^ 3 * areaCoef d +
            τ ^ 2 * (1 / 2) * (1 - 1 / 2) / 2 * (m ^ 3 * τ) := by
        rw [areaCoef]; ring
      rw [e5]
      exact add_le_add (add_le_add a1 a2) le_rfl

theorem split_run {θ lam m : ℝ} (hθ : 0 ≤ θ)
    (hlam : 0 < lam) (hm : 0 < m) (d n k K : ℕ) {p q : Point2D} {τ : ℝ}
    (hpa : 0 ≤ al k p) (hpb : 0 ≤ be k p) (hp : 0 < al k p + be k p)
    (hkK : k ≤ K) (hKn : K ≤ k + n)
    (hqa : 0 ≤ al K q) (hqb : 0 ≤ be K q) (hq : 0 < al K q + be K q)
    (hτ : 0 ≤ τ) (hc : cross p q = m ^ 3 * τ) (hcpos : 0 < cross p q) :
    Run θ lam m (split d n k p q τ) k K (k + pos k p) (K + pos K q) τ ((τ / 2) • (p + q))
        (τ * (gau p + gau q) / 2) ∧
      m ^ 3 * τ ^ 3 * areaCoef d ≤ area ((split d n k p q τ).map Piece.f) := by
  have hposK := pos_mem hqa hqb hq
  -- the case where the arc ends in the cone it starts in
  have stop : ∀ k : ℕ, ∀ p : Point2D, ∀ τ : ℝ, 0 ≤ al k p → 0 ≤ be k p → 0 < al k p + be k p →
      k ≤ K → 0 ≤ al k q → 0 ≤ τ → cross p q = m ^ 3 * τ → 0 < cross p q →
      Run θ lam m (refine k d p q τ) k K (k + pos k p) (K + pos K q) τ ((τ / 2) • (p + q))
          (τ * (gau p + gau q) / 2) ∧
        m ^ 3 * τ ^ 3 * areaCoef d ≤ area ((refine k d p q τ).map Piece.f) := by
    intro k p τ hpa hpb hp hkK hak hτ hc hcpos
    have hcr := cross_cone k p q
    have hbq : 0 < be k q := by
      rcases hpa.lt_or_eq with h | h
      · have h1 : 0 ≤ be k p * al k q := mul_nonneg hpb hak
        have h2 : 0 < al k p * be k q := by linarith
        exact pos_of_mul_pos_right h2 h.le
      · rw [← h, zero_mul] at hcr
        have h1 : 0 ≤ be k p * al k q := mul_nonneg hpb hak
        linarith
    have hqk : 0 < al k q + be k q := by linarith
    obtain ⟨r, a⟩ := refine_run hθ hlam hm k d hpa hpb hp hak hbq.le hqk hτ hc
    have hhi : (k : ℝ) + pos k q ≤ K + pos K q := by
      rcases hkK.lt_or_eq with h | h
      · have h1 : (k : ℝ) + 1 ≤ K := by exact_mod_cast h
        linarith [(pos_mem hak hbq.le hqk).2, hposK.1]
      · rw [h]
    refine ⟨⟨r.good, fun x hx => ?_, r.sorted, r.sum, r.time, r.perim⟩, a⟩
    obtain ⟨a1, a2, a3, a4⟩ := r.range x hx
    exact ⟨a1, a2.trans hkK, a3, a4.trans hhi⟩
  induction n generalizing k p τ with
  | zero =>
    have h : K = k := by omega
    exact stop k p τ hpa hpb hp hkK (by rw [← h]; exact hqa) hτ hc hcpos
  | succ n ih =>
    by_cases hak : 0 ≤ al k q
    · have e : split d (n + 1) k p q τ = refine k d p q τ := ite_eq_left hak
      rw [e]
      exact stop k p τ hpa hpb hp hkK hak hτ hc hcpos
    have hak' : al k q < 0 := not_le.mp hak
    set s := al k p / (al k p - al k q) with hs
    set mid := p + s • (q - p) with hmid
    have e : split d (n + 1) k p q τ =
        refine k d p mid (τ * s) ++ split d n (k + 1) mid q (τ * (1 - s)) := ite_eq_right hak
    have hkK' : k + 1 ≤ K := by
      rcases hkK.lt_or_eq with h | h
      · exact h
      · rw [← h] at hqa; exact absurd hqa hak
    have hden : 0 < al k p - al k q := by linarith
    have hs0 : 0 ≤ s := div_nonneg hpa hden.le
    have hs1 : s < 1 := by rw [hs, div_lt_one hden]; linarith
    have hcr := cross_cone k p q
    have hmida : al k mid = 0 := by
      have e1 : al k mid = al k p + s * (al k q - al k p) := by
        have : mid = (1 - s) • p + s • q := by
          rw [hmid]; ext <;> simp <;> ring
        rw [this, al_add, al_smul, al_smul]; ring
      rw [e1, hs]
      field_simp
      ring
    have hmidb : be k mid = cross p q / (al k p - al k q) := by
      have e1 : be k mid = be k p + s * (be k q - be k p) := by
        have : mid = (1 - s) • p + s • q := by
          rw [hmid]; ext <;> simp <;> ring
        rw [this, be_add, be_smul, be_smul]; ring
      rw [e1, hs, hcr]
      field_simp
      ring
    have hmidpos : 0 < be k mid := by rw [hmidb]; exact div_pos hcpos hden
    have hmidk : al k mid + be k mid > 0 := by rw [hmida]; linarith
    have hmid1 : mid = be k mid • side (k + 1) := by
      have := decomp k mid
      rw [hmida, zero_smul, zero_add] at this
      exact this
    have hna : al (k + 1) mid = be k mid := by
      have h1 : al (k + 1) (side (k + 1)) = 1 := cross_side_succ (k + 1)
      conv_lhs => rw [hmid1]
      rw [al_smul, h1, mul_one]
    have hnb : be (k + 1) mid = 0 := by
      conv_lhs => rw [hmid1]
      rw [be_smul, show be (k + 1) (side (k + 1)) = 0 from cross_self _, mul_zero]
    have hc1 : cross p mid = s * cross p q := by
      rw [hmid, cross_add_right, cross_self, zero_add, cross_smul_right]
      congr 1
      simp only [cross, x_sub, y_sub]; ring
    have hc2 : cross mid q = (1 - s) * cross p q := by
      rw [hmid, cross_add_left, cross_smul_left]
      have : cross (q - p) q = -cross p q := by simp only [cross, x_sub, y_sub]; ring
      rw [this]; ring
    have hτs : 0 ≤ τ * s := mul_nonneg hτ hs0
    have hτs' : 0 ≤ τ * (1 - s) := mul_nonneg hτ (by linarith)
    obtain ⟨r1, a1⟩ := refine_run hθ hlam hm k d (τ := τ * s) hpa hpb hp
      (le_of_eq hmida.symm) hmidpos.le hmidk hτs (by rw [hc1, hc]; ring)
    obtain ⟨r2, a2⟩ := ih (k := k + 1) (p := mid) (τ := τ * (1 - s))
      (by rw [hna]; exact hmidpos.le) (le_of_eq hnb.symm) (by rw [hna, hnb]; linarith)
      hkK' (by omega) hτs' (by rw [hc2, hc]; ring) (by rw [hc2]; exact mul_pos (by linarith) hcpos)
    have hp1 : pos k mid = 1 := by
      unfold pos; rw [hmida, zero_add, div_self hmidpos.ne']
    have hp2 : pos (k + 1) mid = 0 := by
      unfold pos; rw [hnb, zero_div]
    have hmidlo : ((k : ℝ) + pos k mid) = ((k + 1 : ℕ) : ℝ) + pos (k + 1) mid := by
      rw [hp1, hp2]; push_cast; ring
    rw [hmidlo] at r1
    have hlo : (k : ℝ) + pos k p ≤ ((k + 1 : ℕ) : ℝ) + pos (k + 1) mid := by
      rw [hp2]; push_cast; linarith [(pos_mem hpa hpb hp).2]
    have hhi : ((k + 1 : ℕ) : ℝ) + pos (k + 1) mid ≤ K + pos K q := by
      rw [hp2, add_zero]
      have h1 : ((k + 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast hkK'
      linarith [hposK.1]
    have r := r1.append r2 (by omega) (by omega) hkK hlo hhi
    have es : (τ * s / 2) • (p + mid) + (τ * (1 - s) / 2) • (mid + q) = (τ / 2) • (p + q) := by
      rw [hmid]; ext <;> simp <;> ring
    have eτ : τ * s + τ * (1 - s) = τ := by ring
    rw [e]
    constructor
    · refine ⟨r.good, r.range, r.sorted, r.sum.trans es, r.time.trans eτ, r.perim.trans ?_⟩
      have h3 : gau mid ≤ (1 - s) * gau p + s * gau q := by
        have : mid = (1 - s) • p + s • q := by rw [hmid]; ext <;> simp <;> ring
        rw [this]
        refine (gau_add_le _ _).trans ?_
        rw [gau_smul (by linarith), gau_smul hs0]
      have h4 := mul_le_mul_of_nonneg_left h3 hτ
      linarith only [h4]
    · rw [List.map_append, area_append, r1.sum, r2.sum, cross_chords p q mid s τ hc1 hc2, hc]
      refine le_trans ?_ (add_le_add (add_le_add a1 a2) le_rfl)
      have hkey : 0 ≤ m ^ 3 * τ ^ 3 * (s * (1 - s) * (1 / 2 - 3 * areaCoef d)) := by
        refine mul_nonneg (mul_nonneg (pow_nonneg hm.le 3) (pow_nonneg hτ 3))
          (mul_nonneg (mul_nonneg hs0 (by linarith)) ?_)
        linarith [areaCoef_le d]
      linarith only [hkey]

/-! ## Polylines sorted by direction -/

/-- Within one cone, the area under a polyline with increasing slopes is at
least what the area weights of its edges ask for. -/
theorem corner_ineq (j : ℕ) (κ : ℝ) (l : List Point2D)
    (hmem : ∀ u ∈ l, 0 ≤ al j u ∧ 0 ≤ be j u)
    (hs : l.Pairwise fun u v => 0 ≤ cross u v) :
    2 * κ * (l.map (wgt j)).sum - κ ^ 2 / 3 ≤
      (l.map (al j)).sum * (l.map (be j)).sum - area l := by
  have key : ∀ l : List Point2D, (∀ u ∈ l, 0 ≤ al j u ∧ 0 ≤ be j u) →
      (l.Pairwise fun u v => 0 ≤ cross u v) → ∀ t0 Y0 : ℝ, 0 ≤ t0 → t0 ≤ 1 →
      (∀ u ∈ l, 0 < al j u + be j u → t0 ≤ pos j u) →
      2 * κ * ((l.map (wgt j)).sum - ((l.map (al j)).sum - Y0) * (t0 * (1 - t0))) -
          κ ^ 2 * (1 / 3 - (t0 - 2 * t0 ^ 2 + 4 * t0 ^ 3 / 3)) ≤
        (l.map (al j)).sum * (l.map (be j)).sum - area l + Y0 ^ 2 -
          t0 * ((l.map (al j)).sum - Y0) ^ 2 := by
    intro l
    induction l with
    | nil =>
      intro _ _ t0 Y0 h0 h1 _
      simp only [List.map_nil, List.sum_nil, area]
      have h2 : 0 ≤ (1 - t0) * ((Y0 - κ * t0) ^ 2 + κ ^ 2 * (1 - t0) ^ 2 / 3) :=
        mul_nonneg (by linarith) (add_nonneg (sq_nonneg _) (by positivity))
      nlinarith [h2]
    | cons u l ih =>
      intro hmem hs t0 Y0 h0 h1 ht
      obtain ⟨hua, hub⟩ := hmem u List.mem_cons_self
      have hmem' : ∀ v ∈ l, 0 ≤ al j v ∧ 0 ≤ be j v := fun v hv => hmem v (List.mem_cons_of_mem _ hv)
      obtain ⟨hhead, hs'⟩ := List.pairwise_cons.mp hs
      have hsum : ∀ l : List Point2D, l.sum = (l.map (al j)).sum • side j +
          (l.map (be j)).sum • side (j + 1) := by
        intro l
        induction l with
        | nil => simp
        | cons v l ih =>
          simp only [List.sum_cons, List.map_cons, add_smul]
          conv_lhs => rw [decomp j v, ih]
          abel
      have hcr : cross u l.sum = al j u * (l.map (be j)).sum - be j u * (l.map (al j)).sum := by
        rw [cross_cone j u l.sum]
        have h1 : al j l.sum = (l.map (al j)).sum := by
          have e1 : al j (side j) = 1 := cross_side_succ j
          have e2 : al j (side (j + 1)) = 0 := cross_self _
          conv_lhs => rw [hsum l]
          rw [al_add, al_smul, al_smul, e1, e2]; ring
        have h2 : be j l.sum = (l.map (be j)).sum := by
          have e1 : be j (side j) = 0 := cross_self _
          have e2 : be j (side (j + 1)) = 1 := cross_side_succ j
          conv_lhs => rw [hsum l]
          rw [be_add, be_smul, be_smul, e1, e2]; ring
        rw [h1, h2]
      simp only [List.map_cons, List.sum_cons, area]
      rw [hcr]
      rcases (add_nonneg hua hub).lt_or_eq with hg | hg
      swap
      · have h2 : al j u = 0 := by linarith
        have h3 : be j u = 0 := by linarith
        have h4 : wgt j u = 0 := by simp [wgt, h2, h3]
        rw [h2, h3, h4]
        simp only [zero_add, zero_mul, sub_zero]
        exact ih hmem' hs' t0 Y0 h0 h1 fun v hv => ht v (List.mem_cons_of_mem _ hv)
      have htu := ht u List.mem_cons_self hg
      have hp := pos_mem hua hub hg
      set t := pos j u with htdef
      have htl : t * (al j u + be j u) = be j u := by
        rw [htdef, pos, div_mul_cancel₀ _ hg.ne']
      have hwu : wgt j u = (al j u + be j u) * (t * (1 - t)) := by
        have e : al j u = (al j u + be j u) * (1 - t) := by linear_combination htl
        have : wgt j u = be j u * (1 - t) := by
          unfold wgt
          rw [div_eq_iff hg.ne']
          linear_combination (be j u) * e
        rw [this]
        linear_combination (-(1 - t)) * htl
      have hnext : ∀ v ∈ l, 0 < al j v + be j v → t ≤ pos j v := fun v hv hv0 =>
        pos_le_of_cross hg hv0 (hhead v hv)
      have h := ih hmem' hs' t (Y0 + be j u) hp.1 hp.2 hnext
      have hint : 0 ≤ (t - t0) * ((al j u + (l.map (al j)).sum - Y0 - κ * (1 - t0 - t)) ^ 2 +
          κ ^ 2 * (t - t0) ^ 2 / 3) :=
        mul_nonneg (by linarith) (add_nonneg (sq_nonneg _) (by positivity))
      set X' := (l.map (al j)).sum
      set Y' := (l.map (be j)).sum
      set W' := (l.map (wgt j)).sum
      set C' := area l
      set a := al j u with ha
      set b := be j u with hb
      have e1 : X' - (Y0 + b) = (a + X' - Y0) - (a + b) := by ring
      have e2 : t * (X' - (Y0 + b)) ^ 2 =
          t * (a + X' - Y0) ^ 2 - 2 * (a + X' - Y0) * b + b * (a + b) := by
        rw [e1]
        linear_combination (-(2 * (a + X' - Y0)) + (a + b)) * htl
      have e3 : (X' - (Y0 + b)) * (t * (1 - t)) =
          (a + X' - Y0) * (t * (1 - t)) - wgt j u := by
        rw [e1, hwu]; ring
      rw [e2, e3] at h
      linarith only [h, hint]
  have h := key l hmem hs 0 0 le_rfl zero_le_one fun u hu hu0 =>
    (pos_mem (hmem u hu).1 (hmem u hu).2 hu0).1
  simp only [sub_zero, zero_mul, mul_zero] at h
  norm_num at h
  nlinarith [h]

theorem three_cones (l : List Piece) (h3 : ∀ x ∈ l, x.k < 3)
    (hs : l.Pairwise fun x y => x.k ≤ y.k) :
    l = l.filter (fun x => x.k = 0) ++ l.filter (fun x => x.k = 1) ++
      l.filter (fun x => x.k = 2) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    obtain ⟨ha, hs'⟩ := List.pairwise_cons.mp hs
    have iht := ih (fun x hx => h3 x (List.mem_cons_of_mem _ hx)) hs'
    have hnone : ∀ j : ℕ, j < a.k → t.filter (fun x => x.k = j) = [] := by
      intro j hj
      rw [List.filter_eq_nil_iff]
      intro x hx
      have := ha x hx
      simp only [decide_eq_true_eq]
      omega
    have h := h3 a List.mem_cons_self
    have : a.k = 0 ∨ a.k = 1 ∨ a.k = 2 := by omega
    rcases this with h | h | h
    · simp only [List.filter_cons, h]
      simp only [decide_true, ↓reduceIte, List.cons_append, List.cons.injEq, true_and,
        show (0 : ℕ) ≠ 1 by omega, show (0 : ℕ) ≠ 2 by omega, decide_false,
        Bool.false_eq_true]
      exact iht
    · simp only [List.filter_cons, h]
      simp only [decide_true, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ 2 by omega,
        decide_false, Bool.false_eq_true]
      rw [hnone 0 (by omega)] at iht ⊢
      simp only [List.nil_append, List.cons_append, List.cons.injEq, true_and] at iht ⊢
      exact iht
    · simp only [List.filter_cons, h]
      simp only [decide_true, ↓reduceIte, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
        decide_false, Bool.false_eq_true]
      rw [hnone 0 (by omega), hnone 1 (by omega)] at iht ⊢
      simp only [List.nil_append] at iht ⊢
      rw [← iht]

/-- The area of a closed convex polygon with edges sorted into the three cones. -/
theorem closed_area_le (κ : ℝ) (l : List Piece) (h3 : ∀ x ∈ l, x.k < 3)
    (hmem : ∀ x ∈ l, 0 ≤ al x.k x.f ∧ 0 ≤ be x.k x.f)
    (hs : l.Pairwise fun x y => x.k ≤ y.k ∧ (x.k = y.k → 0 ≤ cross x.f y.f))
    (hsum : (l.map Piece.f).sum = 0) :
    area (l.map Piece.f) ≤ ((l.map fun x => al x.k x.f + be x.k x.f).sum / 3) ^ 2 -
      2 * κ * (l.map fun x => wgt x.k x.f).sum + κ ^ 2 := by
  have hl := three_cones l h3 (hs.imp fun h => h.1)
  set F : ℕ → List Piece := fun j => l.filter (fun x => x.k = j) with hF
  set v : ℕ → List Point2D := fun j => (F j).map Piece.f with hv
  have hFk : ∀ j, ∀ x ∈ F j, x.k = j := fun j x hx => by
    have := (List.mem_filter.mp hx).2
    simpa using this
  have hFl : ∀ j, ∀ x ∈ F j, x ∈ l := fun j x hx => (List.mem_filter.mp hx).1
  have hvmem : ∀ j, ∀ u ∈ v j, 0 ≤ al j u ∧ 0 ≤ be j u := by
    intro j u hu
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu
    rw [← hFk j x hx]
    exact hmem x (hFl j x hx)
  have hvs : ∀ j, (v j).Pairwise fun u w => 0 ≤ cross u w := by
    intro j
    refine List.pairwise_map.mpr ?_
    refine (hs.filter (fun x => x.k = j)).imp_of_mem fun {x y} hx hy h => ?_
    exact h.2 (by rw [hFk j x hx, hFk j y hy])
  have hcor := fun j => corner_ineq j κ (v j) (hvmem j) (hvs j)
  have hsumj : ∀ j, (v j).sum = ((v j).map (al j)).sum • side j +
      ((v j).map (be j)).sum • side (j + 1) := by
    intro j
    generalize v j = w
    induction w with
    | nil => simp
    | cons a w ih =>
      simp only [List.sum_cons, List.map_cons, add_smul]
      conv_lhs => rw [decomp j a, ih]
      abel
  have hper : ∀ j, ((F j).map fun x => al x.k x.f + be x.k x.f).sum =
      ((v j).map (al j)).sum + ((v j).map (be j)).sum := by
    intro j
    have e : (F j).map (fun x => al x.k x.f + be x.k x.f) =
        (F j).map (fun x => al j x.f + be j x.f) :=
      List.map_congr_left fun x hx => by rw [hFk j x hx]
    rw [e, hv]
    simp only [List.map_map]
    exact List.sum_map_add
  have hw : ∀ j, ((F j).map fun x => wgt x.k x.f).sum = ((v j).map (wgt j)).sum := by
    intro j
    have e : (F j).map (fun x => wgt x.k x.f) = (F j).map (fun x => wgt j x.f) :=
      List.map_congr_left fun x hx => by rw [hFk j x hx]
    rw [e, hv]
    simp only [List.map_map]
    rfl
  have hlF : l = F 0 ++ F 1 ++ F 2 := hl
  have hlv : l.map Piece.f = v 0 ++ v 1 ++ v 2 := by
    conv_lhs => rw [hlF]
    simp only [List.map_append, hv]
  have hP : (l.map fun x => al x.k x.f + be x.k x.f).sum =
      (((v 0).map (al 0)).sum + ((v 0).map (be 0)).sum) +
        (((v 1).map (al 1)).sum + ((v 1).map (be 1)).sum) +
        (((v 2).map (al 2)).sum + ((v 2).map (be 2)).sum) := by
    conv_lhs => rw [hlF]
    simp only [List.map_append, List.sum_append, hper]
  have hW : (l.map fun x => wgt x.k x.f).sum = ((v 0).map (wgt 0)).sum +
      ((v 1).map (wgt 1)).sum + ((v 2).map (wgt 2)).sum := by
    conv_lhs => rw [hlF]
    simp only [List.map_append, List.sum_append, hw]
  have hclosed : (v 0).sum + (v 1).sum + (v 2).sum = 0 := by
    have := hsum
    rw [hlv] at this
    simpa only [List.sum_append] using this
  rw [hlv, area_append, area_append, hP, hW]
  have h12 : cross (v 0 ++ v 1).sum (v 2).sum = 0 := by
    have e : (v 2).sum = -((v 0).sum + (v 1).sum) := eq_neg_of_add_eq_zero_right hclosed
    rw [List.sum_append, e]
    simp only [cross, x_neg, y_neg]; ring
  rw [h12, add_zero]
  have s0 : side 0 = mk 1 0 := by simp [side]
  have s1 : side 1 = mk (-1) 1 := by simp [side]
  have s2 : side 2 = mk 0 (-1) := by simp [side]
  have s3 : side 3 = mk 1 0 := by simp [side]
  have e0 := hsumj 0
  have e1 := hsumj 1
  have e2 := hsumj 2
  simp only [zero_add, Nat.reduceAdd, s0, s1, s2, s3] at e0 e1 e2
  set X0 := ((v 0).map (al 0)).sum
  set Y0 := ((v 0).map (be 0)).sum
  set X1 := ((v 1).map (al 1)).sum
  set Y1 := ((v 1).map (be 1)).sum
  set X2 := ((v 2).map (al 2)).sum
  set Y2 := ((v 2).map (be 2)).sum
  have hx := congrArg Point2D.x hclosed
  have hy := congrArg Point2D.y hclosed
  rw [e0, e1, e2] at hx hy
  simp only [x_add, y_add, x_smul, y_smul, x_mk, y_mk, x_zero, y_zero] at hx hy
  have h1 : X1 = X0 + Y2 - Y0 := by linarith
  have h2 : Y1 = X0 + Y2 - X2 := by linarith
  have hcr : cross (v 0).sum (v 1).sum = X0 * X1 - X0 * Y1 + Y0 * Y1 := by
    rw [e0, e1]
    simp only [cross, x_add, y_add, x_smul, y_smul, x_mk, y_mk]
    ring
  rw [hcr]
  have c0 := hcor 0
  have c1 := hcor 1
  have c2 := hcor 2
  have hΛ : ((X0 + Y0) + (X1 + Y1) + (X2 + Y2)) / 3 = X0 + Y2 := by rw [h1, h2]; ring
  rw [hΛ]
  have hid : X0 * X1 - X0 * Y1 + Y0 * Y1 =
      (X0 + Y2) ^ 2 - X0 * Y0 - X1 * Y1 - X2 * Y2 := by rw [h1, h2]; ring
  rw [hid]
  linarith

/-! ## A strictly convex polygon in the unit triangle -/

/-- The sum of the lengths of the edges of a polygon in the unit triangle is at
most `3`, when the edges are sorted into the three cones. -/
theorem perimeter_le (W : ℕ → Point2D) (kap : ℕ → ℕ) (h : ℕ) (hh : 0 < h)
    (hper : W h = W 0)
    (hT : ∀ n, W n ∈ LeapsInBounds.Proofs.HeilbronnHull.Heilbronn.unitTriangle)
    (hkap : ∀ n < h, kap n ≤ 2)
    (hmono : ∀ n, n + 1 < h → kap n ≤ kap (n + 1))
    (h0 : kap 0 ≤ 1)
    (hcone : ∀ n < h, 0 ≤ al (kap n) (W (n + 1) - W n) ∧ 0 ≤ be (kap n) (W (n + 1) - W n)) :
    ∑ n ∈ Finset.range h, gau (W (n + 1) - W n) ≤ 3 := by
  set f : ℕ → Point2D → ℝ := fun j u => al j u + be j u with hf
  have flin : ∀ j u v, f j (u - v) = f j u - f j v := by
    intro j u v
    have : u - v = u + (-1 : ℝ) • v := by ext <;> simp <;> ring
    rw [this]
    simp only [hf, al_add, be_add, al_smul, be_smul]; ring
  have f0 : ∀ u : Point2D, f 0 u = u.x + 2 * u.y := by
    intro u
    simp only [hf, al, be, side, cross]
    norm_num; ring
  have f1 : ∀ u : Point2D, f 1 u = -2 * u.x - u.y := by
    intro u
    simp only [hf, al, be, side, cross]
    norm_num; ring
  have f2 : ∀ u : Point2D, f 2 u = u.x - u.y := by
    intro u
    simp only [hf, al, be, side, cross]
    norm_num; ring
  have hgf : ∀ n < h, gau (W (n + 1) - W n) = f (kap n) (W (n + 1)) - f (kap n) (W n) := by
    intro n hn
    rw [gau_eq (hcone n hn).1 (hcone n hn).2, ← flin]
  have key : ∀ n, 0 < n → n ≤ h →
      ∑ i ∈ Finset.range n, gau (W (i + 1) - W i) ≤
        f (kap (n - 1)) (W n) - f (kap 0) (W 0) +
          (if kap 0 = 0 ∧ 0 < kap (n - 1) then 3 else 0) := by
    intro n
    induction n with
    | zero => intro h; omega
    | succ n ih =>
      intro _ hn
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · have e : ¬(kap 0 = 0 ∧ 0 < kap 0) := by omega
        simp only [Finset.sum_range_one, zero_add, Nat.sub_self, ite_eq_right e, add_zero]
        exact (hgf 0 hh).le
      rw [Finset.sum_range_succ, hgf n (by omega), Nat.add_sub_cancel]
      have h1 := ih hn0 (by omega)
      have h2 : kap (n - 1) ≤ kap n := by
        have := hmono (n - 1) (by omega)
        rwa [show n - 1 + 1 = n by omega] at this
      have h3 := hkap n (by omega)
      have h4 : kap 0 ≤ kap (n - 1) := by
        have : ∀ m, m < h → kap 0 ≤ kap m := by
          intro m
          induction m with
          | zero => intro _; exact le_rfl
          | succ m ih => intro hm; exact (ih (by omega)).trans (hmono m hm)
        exact this _ (by omega)
      have hW := hT n
      obtain ⟨hwx, hwy, hwxy⟩ := hW
      have hwx' : 0 ≤ (W n).x := hwx
      have hwy' : 0 ≤ (W n).y := hwy
      have hwxy' : (W n).x + (W n).y ≤ 1 := hwxy
      -- the jump between the linear functions of two cones at a vertex of the triangle
      have jump : f (kap (n - 1)) (W n) - f (kap n) (W n) +
          (if kap 0 = 0 ∧ 0 < kap (n - 1) then 3 else 0) ≤
          (if kap 0 = 0 ∧ 0 < kap n then 3 else 0) := by
        have hk1 : kap (n - 1) = 0 ∨ kap (n - 1) = 1 ∨ kap (n - 1) = 2 := by omega
        have hk2 : kap n = 0 ∨ kap n = 1 ∨ kap n = 2 := by omega
        have hk0 : kap 0 = 0 ∨ kap 0 = 1 := by omega
        rcases hk1 with a | a | a <;> rcases hk2 with b | b | b <;>
          rcases hk0 with c | c <;> rw [a, b, c] <;> (try omega) <;>
          simp [f0, f1, f2] <;> linarith
      linarith
  have h1 := key h hh le_rfl
  rw [hper] at h1
  have hlast := hkap (h - 1) (by omega)
  obtain ⟨hwx, hwy, hwxy⟩ := hT 0
  have hwx' : 0 ≤ (W 0).x := hwx
  have hwy' : 0 ≤ (W 0).y := hwy
  have hwxy' : (W 0).x + (W 0).y ≤ 1 := hwxy
  have hk2 : kap (h - 1) = 0 ∨ kap (h - 1) = 1 ∨ kap (h - 1) = 2 := by omega
  have hk0 : kap 0 = 0 ∨ kap 0 = 1 := by omega
  refine h1.trans ?_
  rcases hk2 with a | a | a <;> rcases hk0 with c | c <;> rw [a, c] <;>
    simp [f0, f1, f2] <;> linarith

/-- The data of a strictly convex polygon read from a lowest vertex: its edges,
their cones, which increase, and slopes that increase within a cone. -/
structure Turning (h : ℕ) (E : ℕ → Point2D) (kap : ℕ → ℕ) : Prop where
  per : ∀ n, E (n + h) = E n
  cone : ∀ n ≤ h, 0 ≤ al (kap n) (E n) ∧ 0 ≤ be (kap n) (E n) ∧ 0 < al (kap n) (E n) + be (kap n) (E n)
  step : ∀ n < h, kap n ≤ kap (n + 1) ∧ kap (n + 1) ≤ kap n + 2
  small : ∀ n < h, kap n ≤ 2
  first : kap 0 ≤ 1
  last : kap h = kap 0 + 3

theorem exists_turning {h : ℕ} [NeZero h] (hh : 3 ≤ h) {V : Fin h → Point2D}
    (hV : StrictlyConvexSeq V) :
    ∃ (s : Fin h) (kap : ℕ → ℕ), Turning h (fun n => edgeVec V (rotIdx h s n)) kap := by
  obtain ⟨s, M, hM1, hMh, hup, hdown⟩ := exists_y_monotone_split hh hV
  set E : ℕ → Point2D := fun n => edgeVec V (rotIdx h s n) with hE
  have hper : ∀ n, E (n + h) = E n := by
    intro n
    have : rotIdx h s (n + h) = rotIdx h s n := by
      ext
      simp only [rotIdx]
      rw [show n + h + s.val = n + s.val + h by ring, Nat.add_mod_right]
    simp only [hE, this]
  have hrot : ∀ n, rotSeq V s (n + 1) - rotSeq V s n = E n := by
    intro n
    simp only [hE, edgeVec, rotSeq_eq_rotIdx, rotIdx_succ hh]
  have hcross : ∀ n, 0 < cross (E n) (E (n + 1)) := by
    intro n
    have h1 := orient_consecutive_pos hh hV (rotIdx h s n)
    have h2 : orient (V (rotIdx h s n)) (V (rotIdx h s n + 1)) (V (rotIdx h s n + 1 + 1)) =
        cross (E n) (E (n + 1)) := by
      simp only [hE, edgeVec, rotIdx_succ hh, orient_def, cross, x_sub, y_sub]; ring
    rwa [h2] at h1
  have hne : ∀ n, ¬((E n).x = 0 ∧ (E n).y = 0) := by
    intro n ⟨h1, h2⟩
    have := hcross n
    rw [cross, h1, h2] at this
    simp at this
  have hy1 : ∀ n < M, 0 ≤ (E n).y := fun n hn => by rw [← hrot]; exact hup n hn
  have hy2 : ∀ n, M ≤ n → n < h → (E n).y ≤ 0 := fun n hn hn' => by
    rw [← hrot]; exact hdown n hn hn'
  have s0 : side 0 = mk 1 0 := by simp [side]
  have s1 : side 1 = mk (-1) 1 := by simp [side]
  have s2 : side 2 = mk 0 (-1) := by simp [side]
  have s3 : side 3 = mk 1 0 := by simp [side]
  have a0 : ∀ u : Point2D, al 0 u = u.x + u.y := fun u => by simp [al, s1, cross]
  have b0 : ∀ u : Point2D, be 0 u = u.y := fun u => by simp [be, s0, cross]
  have a1 : ∀ u : Point2D, al 1 u = -u.x := fun u => by simp [al, s2, cross]
  have b1 : ∀ u : Point2D, be 1 u = -u.x - u.y := fun u => by simp [be, s1, cross]; ring
  have a2 : ∀ u : Point2D, al 2 u = -u.y := fun u => by simp [al, s3, cross]
  have b2 : ∀ u : Point2D, be 2 u = u.x := fun u => by simp [be, s2, cross]
  set base : ℕ → ℕ := fun n =>
    if n < M then (if 0 < (E n).x + (E n).y then 0 else 1)
    else (if (E n).x < 0 then 1 else 2) with hbase
  set kap : ℕ → ℕ := fun n => if n < h then base n else base 0 + 3 with hkap
  have hkaplt : ∀ n < h, kap n = base n := fun n hn => by simp [hkap, hn]
  have hkaph : kap h = base 0 + 3 := by simp [hkap]
  have h0M : 0 < M := by omega
  have h0h : 0 < h := by omega
  have hkap0 : kap 0 = base 0 := hkaplt 0 h0h
  have hbase0 : base 0 ≤ 1 := by
    simp only [hbase, ite_eq_left h0M]; split_ifs <;> omega
  have hbase2 : ∀ n, base n ≤ 2 := by
    intro n; simp only [hbase]; split_ifs <;> omega
  have hconeb : ∀ n < h, 0 ≤ al (base n) (E n) ∧ 0 ≤ be (base n) (E n) ∧
      0 < al (base n) (E n) + be (base n) (E n) := by
    intro n hn
    have hz := hne n
    by_cases hnM : n < M
    · have hy := hy1 n hnM
      by_cases hx : 0 < (E n).x + (E n).y
      · have e : base n = 0 := by simp [hbase, hnM, hx]
        rw [e, a0, b0]
        exact ⟨hx.le, hy, by linarith⟩
      · have e : base n = 1 := by simp [hbase, hnM, hx]
        rw [e, a1, b1]
        have hx' := not_lt.mp hx
        refine ⟨by linarith, by linarith, ?_⟩
        rcases hy.lt_or_eq with h | h
        · linarith
        · have : (E n).x ≠ 0 := fun h0 => hz ⟨h0, h.symm⟩
          have : (E n).x < 0 := lt_of_le_of_ne (by linarith) this
          linarith
    · have hy := hy2 n (by omega) hn
      by_cases hx : (E n).x < 0
      · have e : base n = 1 := by simp [hbase, hnM, hx]
        rw [e, a1, b1]
        exact ⟨by linarith, by linarith, by linarith⟩
      · have e : base n = 2 := by simp [hbase, hnM, hx]
        rw [e, a2, b2]
        have hx' := not_lt.mp hx
        refine ⟨by linarith, hx', ?_⟩
        rcases hx'.lt_or_eq with h | h
        · linarith
        · have : (E n).y ≠ 0 := fun h0 => hz ⟨h.symm, h0⟩
          have : (E n).y < 0 := lt_of_le_of_ne hy this
          linarith
  have hEh : E h = E 0 := by simpa using hper 0
  refine ⟨s, kap, hper, ?_, ?_, ?_, by rw [hkap0]; exact hbase0, by rw [hkaph, hkap0]⟩
  · intro n hn
    rcases hn.lt_or_eq with hn | hn
    · rw [hkaplt n hn]; exact hconeb n hn
    · have e1 : ∀ u, al (base 0 + 3) u = al (base 0) u := fun u => by
        simp only [al, show base 0 + 3 + 1 = base 0 + 1 + 3 by ring, side_add_three]
      have e2 : ∀ u, be (base 0 + 3) u = be (base 0) u := fun u => by
        simp only [be, side_add_three]
      rw [hn, hkaph, rotIdx_h_eq_zero, e1, e2]
      exact hconeb 0 h0h
  · intro n hn
    rcases (show n + 1 < h ∨ n + 1 = h by omega) with hn1 | hn1
    swap
    · -- the closing turn
      have hlast : ¬ n < M := by omega
      have hy := hy2 n (by omega) hn
      have hy0 := hy1 0 h0M
      rw [hn1, hkaph, hkaplt n hn]
      refine ⟨by have := hbase2 n; omega, ?_⟩
      by_cases h01 : base 0 = 1
      swap
      · have : 1 ≤ base n := by simp only [hbase, ite_eq_right hlast]; split_ifs <;> omega
        omega
      have hx0 : (E 0).x + (E 0).y ≤ 0 := by
        by_contra hcon
        have : base 0 = 0 := by simp [hbase, h0M, not_le.mp hcon]
        omega
      have hc := hcross n
      rw [hn1, hEh, cross] at hc
      have hx : 0 < (E n).x := by
        have h1 : 0 ≤ (E n).y * (E 0).x :=
          mul_nonneg_of_nonpos_of_nonpos hy (by linarith)
        have h2 : 0 < (E n).x * (E 0).y := by linarith
        by_contra hcon
        have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hcon) hy0
        linarith
      have : base n = 2 := by simp [hbase, hlast, not_lt.mpr hx.le]
      omega
    · have hc := hcross n
      rw [cross] at hc
      rw [hkaplt n hn, hkaplt (n + 1) hn1]
      refine ⟨?_, by have := hbase2 (n + 1); omega⟩
      by_cases hnM : n + 1 < M
      · have hnM' : n < M := by omega
        have hy := hy1 n hnM'
        have hy' := hy1 (n + 1) hnM
        simp only [hbase, ite_eq_left hnM, ite_eq_left hnM']
        by_cases hx : 0 < (E n).x + (E n).y
        · rw [ite_eq_left hx]; omega
        by_cases hx' : 0 < (E (n + 1)).x + (E (n + 1)).y
        swap
        · rw [ite_eq_right hx, ite_eq_right hx']
        exfalso
        have hx0 := not_lt.mp hx
        have h1 := mul_le_mul_of_nonneg_left
          (show -(E (n + 1)).y ≤ (E (n + 1)).x by linarith) hy
        have h2 := mul_le_mul_of_nonneg_right (show (E n).x ≤ -(E n).y by linarith) hy'
        linarith
      by_cases hnM' : n < M
      · have : base n ≤ 1 := by simp only [hbase, ite_eq_left hnM']; split_ifs <;> omega
        have : 1 ≤ base (n + 1) := by simp only [hbase, ite_eq_right hnM]; split_ifs <;> omega
        omega
      have hy := hy2 n (by omega) hn
      have hy' := hy2 (n + 1) (by omega) hn1
      simp only [hbase, ite_eq_right hnM, ite_eq_right hnM']
      by_cases hx : (E n).x < 0
      · rw [ite_eq_left hx]; split_ifs <;> omega
      by_cases hx' : (E (n + 1)).x < 0
      swap
      · rw [ite_eq_right hx, ite_eq_right hx']
      exfalso
      have h1 := mul_nonpos_of_nonneg_of_nonpos (not_lt.mp hx) hy'
      have h2 := mul_nonneg_of_nonpos_of_nonpos hy hx'.le
      linarith
  · intro n hn
    rw [hkaplt n hn]
    exact hbase2 n

/-! ## The closed curve and the bound -/

/-- The sum of the increments of a monotone function over disjoint ranges. -/
theorem sum_increments_le (F : ℝ → ℝ) (hF : Monotone F) (l : List Piece) (a b : ℝ) (hab : a ≤ b)
    (hl : ∀ x ∈ l, a ≤ x.lo ∧ x.lo ≤ x.hi ∧ x.hi ≤ b)
    (hs : l.Pairwise fun x y => x.hi ≤ y.lo) :
    (l.map fun x => F x.hi - F x.lo).sum ≤ F b - F a := by
  induction l generalizing a with
  | nil => simp only [List.map_nil, List.sum_nil]; linarith [hF hab]
  | cons x t ih =>
    obtain ⟨hx, hs'⟩ := List.pairwise_cons.mp hs
    obtain ⟨h1, h2, h3⟩ := hl x List.mem_cons_self
    have h := ih x.hi h3 (fun y hy => ⟨hx y hy, (hl y (List.mem_cons_of_mem _ hy)).2⟩) hs'
    simp only [List.map_cons, List.sum_cons]
    linarith [hF h1]

/-- The bound for a closed curve: pieces sorted by direction over one full turn. -/
theorem curve_bound {θ m : ℝ} (_hθ : 0 ≤ θ)
    {l : List Piece} {k0 h : ℕ} {t0 : ℝ} (hk0 : k0 ≤ 1) (ht0 : 0 ≤ t0) (ht1 : t0 ≤ 1) {s : Point2D}
    {G A κ : ℝ} (hκ : 0 < κ)
    (hrun : ∀ lam : ℝ, 0 < lam →
      Run θ lam m l k0 (k0 + 3) (k0 + t0) (k0 + t0 + 3) h s G)
    (hs : s = 0) (hG : G ≤ 3) (hA : A ≤ area (l.map Piece.f)) :
    0 ≤ (l.map fun x => wgt x.k x.f).sum ∧
      (l.map fun x => wgt x.k x.f).sum ≤ (1 + κ ^ 2 - A) / (2 * κ) ∧
      ∀ lam : ℝ, 0 < lam → 3 * m * h ≤
        2 * lam * (3 + θ * (l.map fun x => wgt x.k x.f).sum) +
          3 * VV θ 1 / lam ^ 2 := by
  set W := (l.map fun x => wgt x.k x.f).sum with hW
  set P := (l.map fun x => al x.k x.f + be x.k x.f).sum with hP
  have hrun1 := hrun 1 one_pos
  have hgood := hrun1.good
  have hW0 : 0 ≤ W := by
    refine List.sum_nonneg fun a ha => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    exact wgt_nonneg (hgood x hx).al_nonneg (hgood x hx).be_nonneg
  have hP0 : 0 ≤ P := by
    refine List.sum_nonneg fun a ha => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    exact add_nonneg (hgood x hx).al_nonneg (hgood x hx).be_nonneg
  have hP3 : P ≤ 3 := hrun1.perim.trans hG
  have hsum : (l.map Piece.f).sum = 0 := hrun1.sum.trans hs
  refine ⟨hW0, ?_, ?_⟩
  · -- the area: rotate the list so that the cones are 0, 1, 2
    have htw : ∀ (l : List Piece), (l.Pairwise fun x y => x.k ≤ y.k) →
        ∀ x ∈ l.dropWhile (fun x => x.k < 3), 3 ≤ x.k := by
      intro l
      induction l with
      | nil => simp
      | cons a t ih =>
        intro hp x hx
        obtain ⟨ha, hp'⟩ := List.pairwise_cons.mp hp
        by_cases h : a.k < 3
        · rw [List.dropWhile_cons_of_pos (by simpa using h)] at hx
          exact ih hp' x hx
        · rw [List.dropWhile_cons_of_neg (by simpa using h)] at hx
          rcases List.mem_cons.mp hx with rfl | hx
          · omega
          · have := ha x hx; omega
    set lo := l.takeWhile (fun x => x.k < 3) with hlo
    set hi := l.dropWhile (fun x => x.k < 3) with hhi
    have hsplit : lo ++ hi = l := List.takeWhile_append_dropWhile
    have hlo3 : ∀ x ∈ lo, x.k < 3 := fun x hx => by simpa using List.mem_takeWhile_imp hx
    have hhi3 : ∀ x ∈ hi, 3 ≤ x.k := htw l (hrun1.sorted.imp fun h => h.2)
    have hlol : ∀ x ∈ lo, x ∈ l := fun x hx => by
      rw [← hsplit]; exact List.mem_append_left _ hx
    have hhil : ∀ x ∈ hi, x ∈ l := fun x hx => by
      rw [← hsplit]; exact List.mem_append_right _ hx
    set shift : Piece → Piece := fun x => ⟨x.k - 3, x.f, x.lo - 3, x.hi - 3, x.τ⟩ with hshift
    have hsh : ∀ x ∈ hi, ∀ u, al (x.k - 3) u = al x.k u ∧ be (x.k - 3) u = be x.k u ∧
        pos (x.k - 3) u = pos x.k u ∧ wgt (x.k - 3) u = wgt x.k u := by
      intro x hx u
      have h3 := hhi3 x hx
      have e1 : al (x.k - 3) u = al x.k u := by
        unfold al
        rw [← side_add_three (x.k - 3 + 1), show x.k - 3 + 1 + 3 = x.k + 1 by omega]
      have e2 : be (x.k - 3) u = be x.k u := by
        unfold be
        rw [← side_add_three (x.k - 3), show x.k - 3 + 3 = x.k by omega]
      exact ⟨e1, e2, by unfold pos; rw [e1, e2], by unfold wgt; rw [e1, e2]⟩
    set l' := hi.map shift ++ lo with hl'
    have hf : l'.map Piece.f = hi.map Piece.f ++ lo.map Piece.f := by
      rw [hl', List.map_append, List.map_map]; rfl
    have hf0 : l.map Piece.f = lo.map Piece.f ++ hi.map Piece.f := by
      rw [← hsplit, List.map_append]
    have hz : (lo.map Piece.f).sum + (hi.map Piece.f).sum = 0 := by
      rw [← List.sum_append, ← hf0]; exact hsum
    have hsum' : (l'.map Piece.f).sum = 0 := by
      rw [hf, List.sum_append, add_comm]; exact hz
    have harea : area (l'.map Piece.f) = area (l.map Piece.f) := by
      have c : ∀ u v : Point2D, u + v = 0 → cross u v = 0 := by
        intro u v h
        rw [eq_neg_of_add_eq_zero_right h]
        simp only [cross, x_neg, y_neg]; ring
      rw [hf, hf0, area_append, area_append, c _ _ hz, c _ _ (by rw [add_comm]; exact hz)]
      ring
    have hPP : (l'.map fun x => al x.k x.f + be x.k x.f).sum = P := by
      have e : (hi.map shift).map (fun x => al x.k x.f + be x.k x.f) =
          hi.map (fun x => al x.k x.f + be x.k x.f) := by
        rw [List.map_map]
        refine List.map_congr_left fun x hx => ?_
        simp only [Function.comp, hshift, (hsh x hx x.f).1, (hsh x hx x.f).2.1]
      rw [hP, ← hsplit, hl', List.map_append, List.map_append, e, List.sum_append,
        List.sum_append, add_comm]
    have hWW : (l'.map fun x => wgt x.k x.f).sum = W := by
      have e : (hi.map shift).map (fun x => wgt x.k x.f) = hi.map (fun x => wgt x.k x.f) := by
        rw [List.map_map]
        refine List.map_congr_left fun x hx => ?_
        simp only [Function.comp, hshift, (hsh x hx x.f).2.2.2]
      rw [hW, ← hsplit, hl', List.map_append, List.map_append, e, List.sum_append,
        List.sum_append, add_comm]
    have h3' : ∀ x ∈ l', x.k < 3 := by
      intro x hx
      rcases List.mem_append.mp hx with h | h
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
        have := (hrun1.range y (hhil y hy)).2.1
        simp only [hshift]; omega
      · exact hlo3 x h
    have hmem' : ∀ x ∈ l', 0 ≤ al x.k x.f ∧ 0 ≤ be x.k x.f := by
      intro x hx
      rcases List.mem_append.mp hx with h | h
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
        have g := hgood y (hhil y hy)
        simp only [hshift, (hsh y hy y.f).1, (hsh y hy y.f).2.1]
        exact ⟨g.al_nonneg, g.be_nonneg⟩
      · exact ⟨(hgood x (hlol x h)).al_nonneg, (hgood x (hlol x h)).be_nonneg⟩
    -- two pieces in one cone with ordered directions turn left
    have turn : ∀ x y : Piece, x ∈ l → y ∈ l → x.k = y.k → x.hi ≤ y.lo → 0 ≤ cross x.f y.f := by
      intro x y hx hy hk h
      have gx := hgood x hx
      have gy := hgood y hy
      have ay : 0 ≤ al x.k y.f := by rw [hk]; exact gy.al_nonneg
      have by' : 0 ≤ be x.k y.f := by rw [hk]; exact gy.be_nonneg
      refine cross_nonneg_of_pos_le gx.al_nonneg gx.be_nonneg ay by' fun p1 p2 => ?_
      have h1 := (gx.ang p1).2
      have h2 := (gy.ang (by rw [← hk]; exact p2)).1
      rw [← hk] at h2
      linarith
    have hsorted : l'.Pairwise fun x y => x.k ≤ y.k ∧ (x.k = y.k → 0 ≤ cross x.f y.f) := by
      have hlos : lo.Pairwise fun x y => x.hi ≤ y.lo ∧ x.k ≤ y.k :=
        hrun1.sorted.sublist (List.takeWhile_sublist _)
      have his : hi.Pairwise fun x y => x.hi ≤ y.lo ∧ x.k ≤ y.k :=
        hrun1.sorted.sublist (List.dropWhile_sublist _)
      refine List.pairwise_append.mpr ⟨?_, ?_, ?_⟩
      · refine List.pairwise_map.mpr (his.imp_of_mem fun {x y} hx hy h => ?_)
        have h3x := hhi3 x hx
        have h3y := hhi3 y hy
        refine ⟨by simp only [hshift]; omega, fun hk => ?_⟩
        simp only [hshift] at hk ⊢
        exact turn x y (hhil x hx) (hhil y hy) (by omega) h.1
      · exact hlos.imp_of_mem fun {x y} hx hy h =>
          ⟨h.2, fun hk => turn x y (hlol x hx) (hlol y hy) hk h.1⟩
      · intro x' hx' y hy
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hx'
        have h3x := hhi3 x hx
        have rx := hrun1.range x (hhil x hx)
        have ry := hrun1.range y (hlol y hy)
        have hxk : x.k ≤ k0 + 3 := rx.2.1
        have hyk : k0 ≤ y.k := ry.1
        refine ⟨by simp only [hshift]; omega, fun hk => ?_⟩
        simp only [hshift] at hk ⊢
        have ex : x.k = k0 + 3 := by omega
        have ey : y.k = k0 := by omega
        have gx := hgood x (hhil x hx)
        have gy := hgood y (hlol y hy)
        have ax : 0 ≤ al y.k x.f := by rw [← hk, (hsh x hx x.f).1]; exact gx.al_nonneg
        have bx : 0 ≤ be y.k x.f := by rw [← hk, (hsh x hx x.f).2.1]; exact gx.be_nonneg
        refine cross_nonneg_of_pos_le ax bx gy.al_nonneg gy.be_nonneg fun p1 p2 => ?_
        have ep : pos y.k x.f = pos x.k x.f := by rw [← hk, (hsh x hx x.f).2.2.1]
        have p1' : 0 < al x.k x.f + be x.k x.f := by
          rwa [← hk, (hsh x hx x.f).1, (hsh x hx x.f).2.1] at p1
        have h1 := (gx.ang p1').2
        have h2 := (gy.ang p2).1
        have e1 : (x.k : ℝ) = k0 + 3 := by exact_mod_cast ex
        have e2 : (y.k : ℝ) = k0 := by exact_mod_cast ey
        have h3 := rx.2.2.2
        have h4 := ry.2.2.1
        rw [ep]
        linarith
    have h := closed_area_le κ l' h3' hmem' hsorted hsum'
    rw [harea, hPP, hWW] at h
    have h1 : (P / 3) ^ 2 ≤ 1 := by
      have : P / 3 ≤ 1 := by linarith
      exact pow_le_one₀ (by positivity) this
    rw [le_div_iff₀ (by positivity)]
    linarith
  · -- the sum of the inequalities of the pieces
    intro lam hlam
    have hrun' := hrun lam hlam
    have hgood := hrun'.good
    set Ψ : ℝ → ℝ := fun z => ∑ j ∈ Finset.range 6, VV θ (max 0 (min 1 (z - j))) with hΨ
    have hΨm : Monotone Ψ := by
      intro a b hab
      refine Finset.sum_le_sum fun j _ => ?_
      have hm : ∀ z : ℝ, max 0 (min 1 (z - j)) ∈ Set.Icc (0 : ℝ) 1 := fun z =>
        ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      exact monotone_VV θ (max_le_max le_rfl (min_le_min le_rfl (by linarith)))
    set J := VV θ 1 with hJ
    have hΨv : ∀ k : ℕ, k < 6 → ∀ z : ℝ, (k : ℝ) ≤ z → z ≤ k + 1 →
        Ψ z = k * J + VV θ (z - k) := by
      intro k hk z h1 h2
      have hbig : ∀ j : ℕ, j < k → VV θ (max 0 (min 1 (z - j))) = J := by
        intro j hj
        have : (j : ℝ) + 1 ≤ k := by exact_mod_cast hj
        rw [min_eq_left (by linarith), max_eq_right zero_le_one]
      have hsmall : ∀ j : ℕ, k < j → VV θ (max 0 (min 1 (z - j))) = 0 := by
        intro j hj
        have : (k : ℝ) + 1 ≤ j := by exact_mod_cast hj
        rw [max_eq_left (le_trans (min_le_right _ _) (by linarith)), VV_zero]
      have hmid : VV θ (max 0 (min 1 (z - k))) = VV θ (z - k) := by
        rw [min_eq_right (by linarith), max_eq_right (by linarith)]
      have e : ∀ j ∈ Finset.range 6, VV θ (max 0 (min 1 (z - j))) =
          (if j < k then J else 0) + (if j = k then VV θ (z - k) else 0) := by
        intro j _
        rcases lt_trichotomy j k with h | h | h
        · rw [hbig j h, ite_eq_left h, ite_eq_right h.ne, add_zero]
        · rw [h, hmid, ite_eq_right (lt_irrefl k), ite_eq_left rfl, zero_add]
        · rw [hsmall j h, ite_eq_right (by omega), ite_eq_right h.ne', add_zero]
      simp only [hΨ]
      rw [Finset.sum_congr rfl e, Finset.sum_add_distrib]
      interval_cases k <;> simp [Finset.sum_range_succ] <;> ring
    have hk6 : ∀ x ∈ l, x.k < 6 := fun x hx => by
      have := (hrun'.range x hx).2.1; omega
    have hpiece : ∀ x ∈ l, 3 * m * x.τ ≤
        2 * lam * (al x.k x.f + be x.k x.f) + 2 * lam * θ * wgt x.k x.f +
          (Ψ x.hi - Ψ x.lo) / lam ^ 2 := by
      intro x hx
      have g := hgood x hx
      have e1 := hΨv x.k (hk6 x hx) x.hi (g.k_le.trans g.lo_le) g.hi_le
      have e2 := hΨv x.k (hk6 x hx) x.lo g.k_le (g.lo_le.trans g.hi_le)
      have e : Ψ x.hi - Ψ x.lo = VV θ (x.hi - x.k) - VV θ (x.lo - x.k) := by
        rw [e1, e2]; ring
      rw [e]
      have := g.ineq
      linarith
    have hsl := List.sum_le_sum (l := l) hpiece
    have hL : (l.map fun x => 3 * m * x.τ).sum = 3 * m * h := by
      rw [List.sum_map_mul_left, hrun'.time]
    have hR : (l.map fun x => 2 * lam * (al x.k x.f + be x.k x.f) + 2 * lam * θ * wgt x.k x.f +
          (Ψ x.hi - Ψ x.lo) / lam ^ 2).sum =
        2 * lam * P + 2 * lam * θ * W + (l.map fun x => Ψ x.hi - Ψ x.lo).sum / lam ^ 2 := by
      rw [List.sum_map_add, List.sum_map_add, List.sum_map_mul_left, List.sum_map_mul_left]
      simp only [div_eq_mul_inv, List.sum_map_mul_right, hP, hW]
    have htel : (l.map fun x => Ψ x.hi - Ψ x.lo).sum ≤ 3 * J := by
      have h1 := sum_increments_le Ψ hΨm l (k0 + t0) (k0 + t0 + 3) (by linarith)
        (fun x hx => ⟨(hrun'.range x hx).2.2.1, (hgood x hx).lo_le, (hrun'.range x hx).2.2.2⟩)
        (hrun'.sorted.imp fun h => h.1)
      have e1 := hΨv k0 (by omega) (k0 + t0) (by linarith) (by linarith)
      have e2 := hΨv (k0 + 3) (by omega) (k0 + t0 + 3) (by push_cast; linarith)
        (by push_cast; linarith)
      have e3 : (k0 : ℝ) + t0 + 3 - ((k0 + 3 : ℕ) : ℝ) = k0 + t0 - k0 := by push_cast; ring
      rw [e1, e2, e3] at h1
      push_cast at h1
      linarith
    rw [hL, hR] at hsl
    have h1 : (l.map fun x => Ψ x.hi - Ψ x.lo).sum / lam ^ 2 ≤ 3 * J / lam ^ 2 :=
      div_le_div_of_nonneg_right htel (sq_nonneg _)
    have h2 : 2 * lam * P ≤ 2 * lam * 3 := mul_le_mul_of_nonneg_left hP3 (by positivity)
    linarith

/-- **The ear bound that uses the area.** A strictly convex `h`-gon in the unit
triangle, with all ears at least `m³` and twice its area at least `A` (both as
fractions of the triangle's area). -/
theorem ear_bound {h : ℕ} [NeZero h] (hh : 3 ≤ h) {V : Fin h → Point2D}
    (hV : StrictlyConvexSeq V)
    (hT : ∀ i, V i ∈ LeapsInBounds.Proofs.HeilbronnHull.Heilbronn.unitTriangle)
    {m : ℝ} (hm : 0 < m) (hear : ∀ i : Fin h, m ^ 3 ≤ orient (V i) (V (i + 1)) (V (i + 1 + 1)))
    {θ κ : ℝ} (hθ : 0 ≤ θ) (hκ : 0 < κ) (d : ℕ)
    {A : ℝ} (hA : ∀ s : Fin h, A ≤ ∑ n ∈ Finset.range h,
      orient (rotSeq V s 0) (rotSeq V s n) (rotSeq V s (n + 1))) :
    ∃ W : ℝ, 0 ≤ W ∧ W ≤ (1 + κ ^ 2 - (A - h * (m ^ 3 * (1 / 4 - areaCoef d)))) / (2 * κ) ∧
      (m * h) ^ 3 ≤ 3 * VV θ 1 * (3 + θ * W) ^ 2 := by
  obtain ⟨s, kap, ht⟩ := exists_turning hh hV
  set E : ℕ → Point2D := fun n => edgeVec V (rotIdx h s n) with hE
  have h0h : 0 < h := by omega
  set c : ℕ → ℝ := fun n => cross (E n) (E (n + 1)) with hc
  have hcm : ∀ n, m ^ 3 ≤ c n := by
    intro n
    have h1 := hear (rotIdx h s n)
    have h2 : orient (V (rotIdx h s n)) (V (rotIdx h s n + 1)) (V (rotIdx h s n + 1 + 1)) =
        c n := by
      simp only [hc, hE, edgeVec, rotIdx_succ hh, orient_def, cross, x_sub, y_sub]; ring
    rwa [h2] at h1
  have hcpos : ∀ n, 0 < c n := fun n => lt_of_lt_of_le (pow_pos hm 3) (hcm n)
  have hcper : ∀ n, c (n + h) = c n := by
    intro n
    have h1 := ht.per n
    have h2 := ht.per (n + 1)
    rw [show n + 1 + h = n + h + 1 by ring] at h2
    simp only [hc]
    rw [h1, h2]
  -- the two ends of the arc at a vertex are `r n` edges away from it
  set ρ : ℕ → ℝ := fun n => Real.sqrt (m ^ 3 / c n) with hρ
  have hρpos : ∀ n, 0 < ρ n := fun n => Real.sqrt_pos.mpr (div_pos (pow_pos hm 3) (hcpos n))
  have hρ1 : ∀ n, ρ n ≤ 1 := by
    intro n
    simp only [hρ]
    rw [Real.sqrt_le_one, div_le_one (hcpos n)]
    exact hcm n
  have hρc : ∀ n, ρ n ^ 2 * c n = m ^ 3 := by
    intro n
    simp only [hρ]
    rw [Real.sq_sqrt (div_nonneg (pow_pos hm 3).le (hcpos n).le), div_mul_cancel₀ _ (hcpos n).ne']
  have hρper : ∀ n, ρ (n + h) = ρ n := by
    intro n; simp only [hρ, hcper n]
  set r : ℕ → ℝ := fun n => ρ n / 2 with hr
  set r' : ℕ → ℝ := fun n => r (n + (h - 1)) with hr'
  have hr'succ : ∀ n, r' (n + 1) = r n := by
    intro n
    simp only [hr', hr, show n + 1 + (h - 1) = n + h by omega, hρper]
  set T : ℕ → ℝ := fun n => kap n + pos (kap n) (E n) with hTdef
  set slack : ℕ → ℝ := fun n => 1 - r' n - r n with hslack
  have hslack0 : ∀ n, 0 ≤ slack n := by
    intro n
    have h1 := hρ1 n
    have h2 := hρ1 (n + (h - 1))
    simp only [hslack, hr', hr]; linarith
  set left : ℕ → Piece := fun n => ⟨kap n, slack n • E n, T n, T n, 0⟩ with hleft
  set arc : ℕ → List Piece := fun n =>
    split d 2 (kap n) (ρ n • E n) (ρ n • E (n + 1)) 1 with harc
  set chain : ℕ → List Piece := fun n =>
    (List.range n).flatMap (fun i => left i :: arc i) with hchaindef
  have hkmono : ∀ n ≤ h, kap 0 ≤ kap n ∧ T 0 ≤ T n := by
    intro n
    induction n with
    | zero => intro _; exact ⟨le_rfl, le_rfl⟩
    | succ n ih =>
      intro hn
      have h1 := ih (by omega)
      have hk := (ht.step n (by omega)).1
      obtain ⟨a1, b1, g1⟩ := ht.cone n (by omega)
      obtain ⟨a2, b2, g2⟩ := ht.cone (n + 1) hn
      have hTn : T n ≤ T (n + 1) := by
        simp only [hTdef]
        rcases hk.lt_or_eq with hlt | heq
        · have e : (kap n : ℝ) + 1 ≤ kap (n + 1) := by exact_mod_cast hlt
          linarith [(pos_mem a1 b1 g1).2, (pos_mem a2 b2 g2).1]
        · rw [← heq] at a2 b2 g2 ⊢
          have hcr : 0 ≤ cross (E n) (E (n + 1)) := (hcpos n).le
          linarith [pos_le_of_cross g1 g2 hcr]
      exact ⟨h1.1.trans hk, h1.2.trans hTn⟩
  have hTstep : ∀ n < h, T n ≤ T (n + 1) := by
    intro n hn
    have hk := (ht.step n hn).1
    obtain ⟨a1, b1, g1⟩ := ht.cone n hn.le
    obtain ⟨a2, b2, g2⟩ := ht.cone (n + 1) hn
    simp only [hTdef]
    rcases hk.lt_or_eq with hlt | heq
    · have e : (kap n : ℝ) + 1 ≤ kap (n + 1) := by exact_mod_cast hlt
      linarith [(pos_mem a1 b1 g1).2, (pos_mem a2 b2 g2).1]
    · rw [← heq] at a2 b2 g2 ⊢
      have hcr : 0 ≤ cross (E n) (E (n + 1)) := (hcpos n).le
      linarith [pos_le_of_cross g1 g2 hcr]
  set Wv : ℕ → Point2D := fun n => ∑ i ∈ Finset.range n, E i with hWv
  set ψ : ℕ → Point2D := fun n => r' n • E n with hψ
  set Z : ℕ → Point2D := fun n => Wv n - ψ 0 with hZ
  -- one block: the straight part of an edge and the arc at its end
  have hblock : ∀ lam : ℝ, 0 < lam → ∀ n < h,
      Run θ lam m (left n :: arc n) (kap n) (kap (n + 1)) (T n) (T (n + 1)) 1
          (slack n • E n + (r n • E n + r n • E (n + 1)))
          (slack n * gau (E n) + r n * (gau (E n) + gau (E (n + 1)))) ∧
        slack n * r n * c n + m ^ 3 * areaCoef d ≤ area ((left n :: arc n).map Piece.f) := by
    intro lam hlam n hn
    have hk := ht.step n hn
    obtain ⟨a1, b1, g1⟩ := ht.cone n hn.le
    obtain ⟨a2, b2, g2⟩ := ht.cone (n + 1) hn
    have hρn := hρpos n
    have hs0 := hslack0 n
    have p01 := pos_mem a1 b1 g1
    have hleftrun : Run θ lam m [left n] (kap n) (kap n) (T n) (T n) 0
        (slack n • E n) (slack n * gau (E n)) := by
      have hgood : Good θ lam m (left n) := by
        have ha : 0 ≤ al (kap n) (slack n • E n) := by
          rw [al_smul]; exact mul_nonneg hs0 a1
        have hb : 0 ≤ be (kap n) (slack n • E n) := by
          rw [be_smul]; exact mul_nonneg hs0 b1
        refine ⟨ha, hb, ?_, le_rfl, ?_, ?_, ?_⟩
        · simp only [hleft, hTdef]; linarith [p01.1]
        · simp only [hleft, hTdef]; linarith [p01.2]
        · intro hpos
          simp only [hleft] at hpos ⊢
          have hsl : slack n ≠ 0 := by
            intro h0
            rw [h0, zero_smul] at hpos
            simp [al, be, cross] at hpos
          rw [pos_smul hsl]
          exact ⟨le_rfl, le_rfl⟩
        · simp only [hleft, sub_self, zero_div, add_zero, mul_zero]
          exact mul_nonneg (by positivity)
            (add_nonneg (add_nonneg ha hb) (mul_nonneg hθ (wgt_nonneg ha hb)))
      refine ⟨?_, ?_, List.pairwise_singleton _ _, by simp [hleft], by simp [hleft], ?_⟩
      · intro x hx
        rw [List.mem_singleton.mp hx]
        exact hgood
      · intro x hx
        rw [List.mem_singleton.mp hx]
        exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hleft]
        rw [al_smul, be_smul, gau_eq a1 b1, mul_add]
    have hcr : cross (ρ n • E n) (ρ n • E (n + 1)) = m ^ 3 * 1 := by
      rw [cross_smul_left, cross_smul_right, mul_one, ← hρc n, hc]; ring
    have harcrun := split_run hθ hlam hm d 2 (kap n) (kap (n + 1))
      (p := ρ n • E n) (q := ρ n • E (n + 1)) (τ := 1)
      (by rw [al_smul]; exact mul_nonneg hρn.le a1) (by rw [be_smul]; exact mul_nonneg hρn.le b1)
      (by rw [al_smul, be_smul, ← mul_add]; exact mul_pos hρn g1) hk.1 hk.2
      (by rw [al_smul]; exact mul_nonneg hρn.le a2) (by rw [be_smul]; exact mul_nonneg hρn.le b2)
      (by rw [al_smul, be_smul, ← mul_add]; exact mul_pos hρn g2) zero_le_one hcr
      (by rw [hcr, mul_one]; exact pow_pos hm 3)
    obtain ⟨run, har⟩ := harcrun
    have e1 : (kap n : ℝ) + pos (kap n) (ρ n • E n) = T n := by rw [pos_smul hρn.ne']
    have e2 : (kap (n + 1) : ℝ) + pos (kap (n + 1)) (ρ n • E (n + 1)) = T (n + 1) := by
      rw [pos_smul hρn.ne']
    have e3 : ((1 : ℝ) / 2) • (ρ n • E n + ρ n • E (n + 1)) = r n • E n + r n • E (n + 1) := by
      simp only [hr]; ext <;> simp <;> ring
    have e4 : (1 : ℝ) * (gau (ρ n • E n) + gau (ρ n • E (n + 1))) / 2 =
        r n * (gau (E n) + gau (E (n + 1))) := by
      rw [gau_smul hρn.le, gau_smul hρn.le]; simp only [hr]; ring
    rw [e1, e2, e3, e4] at run
    have happ := hleftrun.append run le_rfl le_rfl hk.1 le_rfl (hTstep n hn)
    rw [zero_add] at happ
    refine ⟨happ, ?_⟩
    have hsum : ((arc n).map Piece.f).sum = r n • E n + r n • E (n + 1) := run.sum
    have hlf : (left n).f = slack n • E n := rfl
    simp only [List.map_cons, area]
    rw [hsum, hlf]
    have hcx : cross (slack n • E n) (r n • E n + r n • E (n + 1)) = slack n * r n * c n := by
      rw [cross_smul_left, cross_add_right, cross_smul_right, cross_smul_right, cross_self, hc]
      ring
    have har' : m ^ 3 * areaCoef d ≤ area ((arc n).map Piece.f) := by
      simpa using har
    rw [hcx]
    linarith
  have hsum_block : ∀ n, Wv n - ψ 0 + ψ n + (slack n • E n + (r n • E n + r n • E (n + 1))) =
      Wv (n + 1) - ψ 0 + ψ (n + 1) := by
    intro n
    have e : Wv (n + 1) = Wv n + E n := Finset.sum_range_succ _ _
    have e' : ψ (n + 1) = r n • E (n + 1) := by simp only [hψ, hr'succ]
    have e'' : ψ n = r' n • E n := rfl
    rw [e, e', e'']
    simp only [hslack]
    ext <;> simp <;> ring
  have hchain : ∀ lam : ℝ, 0 < lam → ∀ n ≤ h,
      Run θ lam m (chain n) (kap 0) (kap n) (T 0) (T n) n (Wv n - ψ 0 + ψ n)
          (∑ i ∈ Finset.range n, gau (E i) - r' 0 * gau (E 0) + r' n * gau (E n)) ∧
        ∑ i ∈ Finset.range n, cross (Z i) (E i) + cross (Z n) (ψ n) -
            n * (m ^ 3 * (1 / 4 - areaCoef d)) ≤ area ((chain n).map Piece.f) := by
    intro lam hlam n
    induction n with
    | zero =>
      intro _
      have e0 : chain 0 = [] := by simp [hchaindef]
      have eW : Wv 0 = 0 := by simp [hWv]
      rw [e0]
      constructor
      · refine ⟨by simp, by simp, List.Pairwise.nil, ?_, by simp, ?_⟩
        · simp [eW]
        · simp
      · have eZ : Z 0 = -ψ 0 := by simp only [hZ, eW, zero_sub]
        have : cross (Z 0) (ψ 0) = 0 := by
          rw [eZ]; simp only [cross, x_neg, y_neg]; ring
        simp [this, area]
    | succ n ih =>
      intro hn
      obtain ⟨run, har⟩ := ih (by omega)
      obtain ⟨brun, bar⟩ := hblock lam hlam n (by omega)
      have e : chain (n + 1) = chain n ++ (left n :: arc n) := by
        simp only [hchaindef, List.range_succ, List.flatMap_append, List.flatMap_cons,
          List.flatMap_nil, List.append_nil]
      have hk := (hkmono n (by omega))
      have happ := run.append brun le_rfl hk.1 (ht.step n (by omega)).1 hk.2 (hTstep n (by omega))
      rw [e]
      constructor
      · have eG : ∑ i ∈ Finset.range n, gau (E i) - r' 0 * gau (E 0) + r' n * gau (E n) +
              (slack n * gau (E n) + r n * (gau (E n) + gau (E (n + 1)))) =
            ∑ i ∈ Finset.range (n + 1), gau (E i) - r' 0 * gau (E 0) +
              r' (n + 1) * gau (E (n + 1)) := by
          rw [Finset.sum_range_succ, hr'succ]; simp only [hslack]; ring
        have et : (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [hsum_block, eG, et] at happ
        exact happ
      · rw [List.map_append, area_append, run.sum, brun.sum]
        have eW : Wv (n + 1) = Wv n + E n := Finset.sum_range_succ _ _
        have eZ : Z (n + 1) = Z n + E n := by
          simp only [hZ, eW]; abel
        have eS : Wv n - ψ 0 + ψ n = Z n + r' n • E n := rfl
        have es : slack n • E n + (r n • E n + r n • E (n + 1)) =
            E n - r' n • E n + r n • E (n + 1) := by
          simp only [hslack]; ext <;> simp <;> ring
        have eψ1 : ψ (n + 1) = r n • E (n + 1) := by simp only [hψ, hr'succ]
        have eψ : ψ n = r' n • E n := rfl
        have hcross : cross (Z n + r' n • E n) (E n - r' n • E n + r n • E (n + 1)) =
            cross (Z n) (E n) - cross (Z n) (ψ n) + cross (Z (n + 1)) (ψ (n + 1)) -
              r n * c n + r' n * r n * c n := by
          rw [eZ, eψ1, eψ, hc]
          simp only [cross, x_add, y_add, x_sub, y_sub, x_smul, y_smul]
          ring
        have hr2 : r n ^ 2 * c n = m ^ 3 / 4 := by
          have := hρc n
          simp only [hr]; linear_combination this / 4
        have hsl : slack n * r n * c n = r n * c n - r' n * r n * c n - r n ^ 2 * c n := by
          simp only [hslack]; ring
        rw [eS, es, hcross, Finset.sum_range_succ]
        push_cast
        linarith only [har, bar, hr2, hsl]
  -- the closed curve
  have hEsum : Wv h = 0 := by
    have e : ∀ i, E i = rotSeq V s (i + 1) - rotSeq V s i := by
      intro i
      simp only [hE, edgeVec, rotSeq_eq_rotIdx, rotIdx_succ hh]
    have e2 : ∑ i ∈ Finset.range h, E i = rotSeq V s h - rotSeq V s 0 := by
      rw [Finset.sum_congr rfl fun i _ => e i]
      exact Finset.sum_range_sub (rotSeq V s) h
    have e3 : rotSeq V s h = rotSeq V s 0 := by
      rw [rotSeq_eq_rotIdx, rotSeq_eq_rotIdx, rotIdx_h_eq_zero]
    simp only [hWv]
    rw [e2, e3, sub_self]
  have hEh : E h = E 0 := by
    have := ht.per 0
    rwa [zero_add] at this
  have hr'h : r' h = r' 0 := by
    have h1 := hρper (h - 1)
    simp only [hr', hr, show h + (h - 1) = h - 1 + h by omega, zero_add, h1]
  have hψh : ψ h = ψ 0 := by simp only [hψ, hr'h, hEh]
  set t0 := pos (kap 0) (E 0) with ht0def
  have hTh : T h = T 0 + 3 := by
    have e1 : al (kap 0 + 3) (E 0) = al (kap 0) (E 0) := by
      simp only [al, show kap 0 + 3 + 1 = kap 0 + 1 + 3 by ring, side_add_three]
    have e2 : be (kap 0 + 3) (E 0) = be (kap 0) (E 0) := by simp only [be, side_add_three]
    simp only [hTdef, ht.last, hEh, pos, e1, e2]
    push_cast; ring
  obtain ⟨a0, b0, g0⟩ := ht.cone 0 (by omega)
  have p0 := pos_mem a0 b0 g0
  have hrunh : ∀ lam : ℝ, 0 < lam →
      Run θ lam m (chain h) (kap 0) (kap 0 + 3) (kap 0 + t0) (kap 0 + t0 + 3) h 0
        (∑ i ∈ Finset.range h, gau (E i)) := by
    intro lam hlam
    have h1 := (hchain lam hlam h le_rfl).1
    rw [hEsum, hψh, hEh, hr'h, ht.last, hTh] at h1
    have e1 : (0 : Point2D) - ψ 0 + ψ 0 = 0 := by abel
    have e2 : ∑ i ∈ Finset.range h, gau (E i) - r' 0 * gau (E 0) + r' 0 * gau (E 0) =
        ∑ i ∈ Finset.range h, gau (E i) := by ring
    rw [e1, e2] at h1
    exact h1
  have hper : ∑ i ∈ Finset.range h, gau (E i) ≤ 3 := by
    have e : ∀ i, E i = rotSeq V s (i + 1) - rotSeq V s i := by
      intro i
      simp only [hE, edgeVec, rotSeq_eq_rotIdx, rotIdx_succ hh]
    rw [Finset.sum_congr rfl fun i _ => by rw [e i]]
    refine perimeter_le (rotSeq V s) kap h h0h ?_ (fun n => hT _) (fun n hn => ht.small n hn)
      (fun n hn => (ht.step n (by omega)).1) ht.first fun n hn => ?_
    · rw [rotSeq_eq_rotIdx, rotSeq_eq_rotIdx, rotIdx_h_eq_zero]
    · rw [← e n]
      exact ⟨(ht.cone n hn.le).1, (ht.cone n hn.le).2.1⟩
  have harea : A - h * (m ^ 3 * (1 / 4 - areaCoef d)) ≤ area ((chain h).map Piece.f) := by
    have h1 := (hchain 1 one_pos h le_rfl).2
    have hz : cross (Z h) (ψ h) = 0 := by
      have eZ : Z h = -ψ 0 := by simp only [hZ, hEsum, zero_sub]
      rw [eZ, hψh]; simp only [cross, x_neg, y_neg]; ring
    have hZs : ∑ i ∈ Finset.range h, cross (Z i) (E i) =
        ∑ n ∈ Finset.range h,
          orient (rotSeq V s 0) (rotSeq V s n) (rotSeq V s (n + 1)) := by
      have e : ∀ i, E i = rotSeq V s (i + 1) - rotSeq V s i := by
        intro i
        simp only [hE, edgeVec, rotSeq_eq_rotIdx, rotIdx_succ hh]
      have hW : ∀ i, Wv i = rotSeq V s i - rotSeq V s 0 := by
        intro i
        have : ∑ j ∈ Finset.range i, E j = rotSeq V s i - rotSeq V s 0 := by
          rw [Finset.sum_congr rfl fun j _ => e j]
          exact Finset.sum_range_sub (rotSeq V s) i
        simpa only [hWv] using this
      have h2 : ∑ i ∈ Finset.range h, cross (Z i) (E i) =
          ∑ i ∈ Finset.range h, cross (Wv i) (E i) - cross (ψ 0) (Wv h) := by
        have e3 : ∀ n, ∑ i ∈ Finset.range n, cross (Z i) (E i) =
            ∑ i ∈ Finset.range n, cross (Wv i) (E i) - cross (ψ 0) (Wv n) := by
          intro n
          induction n with
          | zero =>
            have eW0 : Wv 0 = 0 := by simp [hWv]
            simp [eW0]
          | succ n ih =>
            have eW : Wv (n + 1) = Wv n + E n := Finset.sum_range_succ _ _
            have eZ : cross (Z n) (E n) = cross (Wv n) (E n) - cross (ψ 0) (E n) := by
              simp only [hZ, cross, x_sub, y_sub]; ring
            rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, eW, cross_add_right, eZ]
            ring
        exact e3 h
      rw [h2, hEsum, cross_zero_right, sub_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hW i, e i]
      simp only [orient_def, cross, x_sub, y_sub]; ring
    rw [hz, add_zero, hZs] at h1
    linarith [hA s]
  obtain ⟨hW0, hWle, hineq⟩ := curve_bound hθ (m := m) (l := chain h) (k0 := kap 0) (h := h)
    (t0 := t0) ht.first p0.1 p0.2 (κ := κ) hκ hrunh rfl hper harea
  refine ⟨_, hW0, hWle, ?_⟩
  set W := ((chain h).map fun x => wgt x.k x.f).sum
  set X := 3 + θ * W with hX
  have hXpos : 0 < X := by
    have := mul_nonneg hθ hW0
    linarith
  have hhpos : (0 : ℝ) < h := by exact_mod_cast h0h
  have hmh : 0 < m * h := mul_pos hm hhpos
  have h1 := hineq (m * h / X) (div_pos hmh hXpos)
  have e1 : 2 * (m * h / X) * X = 2 * (m * h) := by
    field_simp
  have e2 : 3 * VV θ 1 / (m * h / X) ^ 2 =
      3 * VV θ 1 * X ^ 2 / (m * h) ^ 2 := by
    have := hXpos.ne'
    have := hmh.ne'
    field_simp
  rw [e1, e2] at h1
  have h2 : m * h ≤ 3 * VV θ 1 * X ^ 2 / (m * h) ^ 2 := by linarith
  rw [le_div_iff₀ (by positivity)] at h2
  calc (m * h) ^ 3 = m * h * (m * h) ^ 2 := by ring
    _ ≤ 3 * VV θ 1 * X ^ 2 := h2

end LeapsInBounds.Proofs.HeilbronnTriangleAffine
