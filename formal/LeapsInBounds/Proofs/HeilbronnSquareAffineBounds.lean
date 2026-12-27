module

public import LeapsInBounds.Proofs.HeilbronnSquareAffine
public import Mathlib.Analysis.Convex.KreinMilman

/-!
# Heilbronn upper bounds in a square, `n = 10` to `36`

With `h` points on the convex hull, the hull can be triangulated into
`2n - h - 2` triangles, so `b (2n - h - 2)` is at most the hull's area, and its
smallest ear is bounded by `HeilbronnSquareAffine.ear_bound`, which improves
the bound `32 / h³` of D. Trela (arXiv:2611.33233) when the hull is large. Each
`H(n) ≤ p / q` below is a check over `3 ≤ h ≤ n`: either
`q ≤ p (2n - h - 2)`, or numbers `θ`, `κ` (and an upper bound `J` for the swept
angle at `θ`) for which `b > p / q` contradicts the ear bound.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.HeilbronnSquareAffineBounds

open LeapsInBounds.Proofs.HeilbronnHull
open LeapsInBounds.Proofs.HeilbronnHull.Point2D
open LeapsInBounds.Proofs.HeilbronnCubic
open LeapsInBounds.Proofs.HeilbronnSquareAffine
open LeapsInBounds.Proofs.HeilbronnTriangleAffine (VV VV_step VV_zero monotone_VV areaCoef areaCoef_eq)
open LeapsInBounds.Proofs.HeilbronnHull.Heilbronn MeasureTheory Set

/-! ## The convex hull as a strictly convex polygon -/

/-- The vertices of the convex hull of `n ≥ 3` points in general position, in
order, form a strictly convex `h`-gon with the same convex hull. -/
theorem exists_hull_polygon {n : ℕ} (hn : 3 ≤ n) {x : Fin n → Point2D} (hx : NoThreeCollinear x) :
    ∃ V : Fin (hullCount x) → Point2D, StrictlyConvexSeq V ∧ (∀ i, ∃ j, V i = x j) ∧
      convexHull ℝ (range x) ⊆ convexHull ℝ (range V) := by
  classical
  have h3 : 3 ≤ hullCount x := three_le_hullCount hn hx
  set H := Finset.univ.filter fun i => x i ∉ convexHull ℝ (x '' {j | j ≠ i}) with hH
  have hcard : H.card = hullCount x := by
    unfold hullCount
    rw [hH]
  set h := hullCount x with hh
  set e := H.orderEmbOfFin hcard with he
  have heH : ∀ i, e i ∈ H := fun i => H.orderEmbOfFin_mem hcard i
  set y : Fin h → Point2D := fun i => x (e i) with hy
  have hyc : NoThreeCollinear y := fun i j k hij hik hjk =>
    hx _ _ _ (e.injective.ne hij) (e.injective.ne hik) (e.injective.ne hjk)
  have hcount : hullCount y = h := by
    unfold hullCount
    rw [Finset.filter_true_of_mem, Finset.card_univ, Fintype.card_fin]
    intro i _ hmem
    have h1 := (Finset.mem_filter.mp (heH i)).2
    refine h1 (convexHull_mono ?_ hmem)
    rintro _ ⟨j, hj, rfl⟩
    exact ⟨e j, e.injective.ne hj, rfl⟩
  obtain ⟨σ, hσ, hc⟩ : ∃ σ : Fin h → Fin h, Function.Injective σ ∧ ConvexChain (y ∘ σ) := by
    have := exists_hull_chain y h3 hyc
    rwa [hcount] at this
  obtain ⟨π, hπ, hconv⟩ := hc.exists_seq h3
  refine ⟨(y ∘ σ) ∘ π, hconv, fun i => ⟨e (σ (π i)), rfl⟩, ?_⟩
  have hsurj : Function.Surjective (σ ∘ π) := Finite.surjective_of_injective (hσ.comp hπ)
  have hrange : x '' (H : Set (Fin n)) ⊆ range ((y ∘ σ) ∘ π) := by
    rintro _ ⟨i, hi, rfl⟩
    have : i ∈ range e := by
      rw [he, Finset.range_orderEmbOfFin]; exact hi
    obtain ⟨j, rfl⟩ := this
    obtain ⟨k, hk⟩ := hsurj j
    exact ⟨k, by simp only [hy, Function.comp] at hk ⊢; rw [hk]⟩
  refine Subset.trans ?_ (convexHull_mono hrange)
  -- a finite set and its extreme points have the same convex hull
  set K := convexHull ℝ (range x) with hK
  have hKc : IsCompact K := (finite_range x).isCompact_convexHull ℝ
  have hext : K.extremePoints ℝ ⊆ x '' (H : Set (Fin n)) := by
    intro p hp
    have hpr : p ∈ range x := extremePoints_convexHull_subset hp
    obtain ⟨i, rfl⟩ := hpr
    refine ⟨i, ?_, rfl⟩
    rw [hH, Finset.coe_filter]
    refine ⟨Finset.mem_univ _, fun hmem => ?_⟩
    have h1 := (convex_convexHull ℝ (range x)).mem_extremePoints_iff_mem_sdiff_convexHull_sdiff.mp hp
    refine h1.2 (convexHull_mono ?_ hmem)
    rintro _ ⟨j, hj, rfl⟩
    exact ⟨subset_convexHull ℝ _ (mem_range_self j), distinct_of_noThree hx hn hj⟩
  have hfin : (x '' (H : Set (Fin n))).Finite := (Finset.finite_toSet H).image x
  have h1 := closure_convexHull_extremePoints hKc (convex_convexHull ℝ (range x))
  rw [← h1]
  exact closure_minimal (convexHull_mono hext) (hfin.isCompact_convexHull ℝ).isClosed

/-- The area of a strictly convex polygon is at most the area of its fan. -/
theorem volume_hull_le {h : ℕ} [NeZero h] (hh : 3 ≤ h) {V : Fin h → Point2D}
    (hV : StrictlyConvexSeq V) (s : Fin h) :
    volume (convexHull ℝ (range V)) ≤ ENNReal.ofReal ((∑ n ∈ Finset.range h,
      orient (rotSeq V s 0) (rotSeq V s n) (rotSeq V s (n + 1))) / 2) := by
  have h0h : 0 < h := by omega
  set Q : Fin h → Point2D := fun i => rotSeq V s i.val with hQ
  set q : ℕ → Fin h := fun a => ⟨(a + 1) % h, Nat.mod_lt _ h0h⟩ with hq
  set i0 : Fin h := ⟨0, h0h⟩ with hi0
  have hQq : ∀ a, a + 1 < h → Q (q a) = rotSeq V s (a + 1) := by
    intro a ha
    simp only [hQ, hq, Nat.mod_eq_of_lt ha]
  have hQ0 : Q i0 = rotSeq V s 0 := rfl
  have hord : ∀ a b, a < b → b < h - 1 → 0 < orient (Q i0) (Q (q a)) (Q (q b)) := by
    intro a b hab hb
    rw [hQ0, hQq a (by omega), hQq b (by omega)]
    exact rotSeq_convex hV s (by omega) (by omega) (by omega)
  have hS : ∀ a ∈ Finset.range (h - 1), a < h - 1 := fun a ha => Finset.mem_range.mp ha
  have h2 : 2 ≤ (Finset.range (h - 1)).card := by rw [Finset.card_range]; omega
  have hnr : NoReflex Q q (Finset.range (h - 1)) := by
    rintro b hb ⟨c, hc, hcb⟩ ⟨c', hc', hbc⟩
    obtain ⟨p1, p2, -⟩ := prv_spec hc hcb
    obtain ⟨n1, n2, -⟩ := nxt_spec hc' hbc
    have p3 := hS _ p1
    have n3 := hS _ n1
    have b3 := hS _ hb
    rw [hQq _ (by omega), hQq _ (by omega), hQq _ (by omega)]
    exact rotSeq_convex hV s (by omega) (by omega) (by omega)
  have hrange : range V ⊆ insert (Q i0) ((fun a => Q (q a)) '' (Finset.range (h - 1) : Set ℕ)) := by
    rintro _ ⟨j, rfl⟩
    have hj := j.isLt
    have hs := s.isLt
    set k := (j.val + (h - s.val)) % h with hk
    have hkh : k < h := Nat.mod_lt _ h0h
    have hVk : V j = rotSeq V s k := by
      unfold rotSeq
      congr 1
      ext
      simp only
      rw [hk, Nat.mod_add_mod, show j.val + (h - s.val) + s.val = j.val + h by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · exact Or.inl (by rw [hVk, h0, hQ0])
    · refine Or.inr ⟨k - 1, ?_, ?_⟩
      · rw [Finset.coe_range]; exact Set.mem_Iio.mpr (by omega)
      · simp only
        rw [hQq _ (by omega), hVk, show k - 1 + 1 = k by omega]
  have hcover : convexHull ℝ (range V) ⊆
      ⋃ a ∈ Finset.range (h - 2), (Triangle.mk (Q i0) (Q (q a)) (Q (q (a + 1)))).toSet := by
    intro p hp
    have hp' := convexHull_mono hrange hp
    obtain ⟨a, ha, ⟨c, hc, hac⟩, hpa⟩ := fanCover_of_mem_hull hord hS h2 hnr hp'
    have c3 := hS _ hc
    rw [nxt_range (by omega)] at hpa
    exact mem_iUnion₂.mpr ⟨a, Finset.mem_range.mpr (by omega), hpa⟩
  have hsum : ∑ n ∈ Finset.range h,
        orient (rotSeq V s 0) (rotSeq V s n) (rotSeq V s (n + 1)) =
      ∑ a ∈ Finset.range (h - 2),
        orient (rotSeq V s 0) (rotSeq V s (a + 1)) (rotSeq V s (a + 2)) := by
    obtain ⟨k, rfl⟩ : ∃ k, h = k + 2 := ⟨h - 2, by omega⟩
    have hlast : rotSeq V s (k + 1 + 1) = rotSeq V s 0 := by
      unfold rotSeq
      congr 1
      ext
      simp [show k + 1 + 1 = k + 2 from rfl]
    rw [Finset.sum_range_succ, Finset.sum_range_succ', Nat.add_sub_cancel]
    rw [hlast]
    simp
  have hpos : ∀ a ∈ Finset.range (h - 2),
      0 ≤ orient (rotSeq V s 0) (rotSeq V s (a + 1)) (rotSeq V s (a + 2)) := by
    intro a ha
    have := Finset.mem_range.mp ha
    exact (rotSeq_convex hV s (by omega) (by omega) (by omega)).le
  refine (measure_mono hcover).trans ((measure_biUnion_finset_le _ _).trans ?_)
  rw [hsum, Finset.sum_div, ENNReal.ofReal_sum_of_nonneg fun a ha => by
    have := hpos a ha; positivity]
  refine Finset.sum_le_sum fun a ha => ?_
  have := Finset.mem_range.mp ha
  have e : (Triangle.mk (Q i0) (Q (q a)) (Q (q (a + 1)))).signedArea2 =
      orient (rotSeq V s 0) (rotSeq V s (a + 1)) (rotSeq V s (a + 2)) := by
    show orient (Q i0) (Q (q a)) (Q (q (a + 1))) = _
    rw [hQ0, hQq a (by omega), hQq (a + 1) (by omega)]
  rw [volume_toSet, e, abs_of_nonneg (hpos a ha)]

/-! ## From the points to the polygon -/

/-- `n` points in the unit square with all triangles of area at least `b > 0`:
with `h` points on the hull, `(2n - h - 2) b ≤ 1`, and the hull satisfies the
ear bound with area at least `(2n - h - 2) 2b`. -/
theorem square_core {n : ℕ} (hn : 3 ≤ n) {b : ℝ} (hb : 0 < b) {x : Fin n → Point2D}
    (h : IsSpread unitSquare b x) :
    ∃ k : ℕ, 3 ≤ k ∧ k ≤ n ∧ ((2 * n - k - 2 : ℕ) : ℝ) * b ≤ 1 ∧
      ∀ θ κ : ℝ, ∀ d : ℕ, 0 ≤ θ → 0 < κ →
        ∃ W : ℝ, 0 ≤ W ∧ W ≤ (2 + 4 * κ ^ 2 / 3 - (((2 * n - k - 2 : ℕ) : ℝ) * (2 * b) -
            k * ((2 * b) * (1 / 4 - areaCoef d)))) / (2 * κ) ∧
          (2 * b) * (k : ℝ) ^ 3 ≤ 4 * VV θ 1 * (4 + θ * W) ^ 2 := by
  have hx := noThreeCollinear_of_spread hb h
  have h3 := three_le_hullCount hn hx
  have hkn := hullCount_le' x
  obtain ⟨V, hV, hVx, hhull⟩ := exists_hull_polygon hn hx
  generalize hk : hullCount x = k at h3 hkn V hV hVx hhull
  have hconv : convexHull ℝ (range x) ⊆ unitSquare :=
    convexHull_min (by rintro _ ⟨i, rfl⟩; exact h.1 i) convex_unitSquare
  have hfin1 : volume unitSquare ≠ ⊤ := by rw [volume_unitSquare]; simp
  have hfin : volume (convexHull ℝ (range x)) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin1 (measure_mono hconv)
  have h' : IsSpread (convexHull ℝ (range x)) b x :=
    ⟨fun i => subset_convexHull ℝ _ (mem_range_self i), h.2⟩
  have htri := le_of_hullCount (convex_convexHull ℝ (range x)) hfin hn hb h'
  have htri' : b ≤ (volume (convexHull ℝ (range x))).toReal / (2 * n - k - 2 : ℕ) := by
    rw [← hk]; exact htri
  set N := 2 * n - k - 2 with hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have : NeZero k := ⟨by omega⟩
  have hNb : (N : ℝ) * b ≤ (volume (convexHull ℝ (range x))).toReal := by
    rw [le_div_iff₀ hN0] at htri'; linarith
  have hfan : ∀ s : Fin k, (N : ℝ) * (2 * b) ≤ ∑ n ∈ Finset.range k,
      orient (rotSeq V s 0) (rotSeq V s n) (rotSeq V s (n + 1)) := by
    intro s
    have h1 := volume_hull_le h3 hV s
    have h2 := (measure_mono hhull).trans h1
    have h4 : 0 ≤ ∑ n ∈ Finset.range k,
        orient (rotSeq V s 0) (rotSeq V s n) (rotSeq V s (n + 1)) := by
      refine Finset.sum_nonneg fun a ha => ?_
      have ha' := Finset.mem_range.mp ha
      rcases Nat.eq_zero_or_pos a with rfl | ha0
      · simp
      rcases (show a + 1 < k ∨ a + 1 = k by omega) with hl | hl
      · exact (rotSeq_convex hV s ha0 (by omega) hl).le
      · have e : rotSeq V s (a + 1) = rotSeq V s 0 := by
          rw [hl, rotSeq_eq_rotIdx, rotSeq_eq_rotIdx, rotIdx_h_eq_zero]
        simp [e]
    have h5 := ENNReal.toReal_le_of_le_ofReal (by positivity) h2
    linarith
  have h1 : (N : ℝ) * b ≤ 1 := by
    have h2 := ENNReal.toReal_mono hfin1 (measure_mono hconv)
    rw [volume_unitSquare, ENNReal.toReal_one] at h2
    linarith
  refine ⟨k, h3, hkn, h1, fun θ κ d hθ hκ => ?_⟩
  set m : ℝ := (2 * b) ^ ((3 : ℕ) : ℝ)⁻¹ with hm
  have hm0 : 0 < m := Real.rpow_pos_of_pos (by linarith) _
  have hm3 : m ^ 3 = 2 * b := Real.rpow_inv_natCast_pow (by linarith) (by norm_num)
  have hVinj := hV.injective h3
  have hear : ∀ i : Fin k, m ^ 3 ≤ orient (V i) (V (i + 1)) (V (i + 1 + 1)) := by
    intro i
    obtain ⟨d1, d2, d3⟩ := fin_three_consecutive h3 i
    obtain ⟨j1, e1⟩ := hVx i
    obtain ⟨j2, e2⟩ := hVx (i + 1)
    obtain ⟨j3, e3⟩ := hVx (i + 1 + 1)
    have n12 : j1 ≠ j2 := fun hj => d1 (hVinj (by rw [e1, e2, hj]))
    have n23 : j2 ≠ j3 := fun hj => d2 (hVinj (by rw [e2, e3, hj]))
    have n13 : j1 ≠ j3 := fun hj => d3 (hVinj (by rw [e1, e3, hj]))
    have h2 := h.2 j1 j2 j3 n12 n23 n13
    rw [heilbronnArea_eq_orient, ← e1, ← e2, ← e3,
      abs_of_pos (orient_consecutive_pos h3 hV i)] at h2
    rw [hm3]; linarith
  have hT : ∀ i, V i ∈ unitSquare := by
    intro i
    obtain ⟨j, e⟩ := hVx i
    rw [e]; exact h.1 j
  obtain ⟨W, hW0, hW, hbound⟩ := ear_bound h3 hV hT hm0 hear hθ hκ d hfan
  refine ⟨W, hW0, ?_, ?_⟩
  · rw [← hm3] at hW ⊢
    exact hW
  · rw [← hm3, ← mul_pow]
    exact hbound

/-! ## The check for one hull size -/

/-- What shows `b ≤ B` for hull size `k`: the triangulation alone, or numbers
`θ`, `κ` and an upper bound `J` for the swept angle, for the ear bound with `2⁶`
chords to each arc. -/
def Cert (n k : ℕ) (B : ℝ) : Prop :=
  1 ≤ ((2 * n - k - 2 : ℕ) : ℝ) * B ∨
    ∃ θ κ J : ℝ, 0 ≤ θ ∧ VV θ 1 ≤ J ∧ 0 < κ ∧
      0 ≤ ((2 * n - k - 2 : ℕ) : ℝ) - k * (683 / 8192) ∧
      4 * J *
          (4 + θ * (2 + 4 * κ ^ 2 / 3 -
            (((2 * n - k - 2 : ℕ) : ℝ) - k * (683 / 8192)) * (2 * B)) / (2 * κ)) ^ 2 ≤
        2 * B * (k : ℝ) ^ 3

theorem square_upperBound_of_cert {n : ℕ} (hn : 3 ≤ n) {B : ℝ} (hB : 0 < B)
    (hcert : ∀ k ∈ Finset.Icc 3 n, Cert n k B) : UpperBound unitSquare n B := by
  intro b x hs
  rcases le_or_gt b 0 with hb | hb
  · exact hb.trans hB.le
  by_contra hcon
  have hF : 2 * B < 2 * b := by linarith [not_le.mp hcon]
  obtain ⟨k, h3, hkn, h1, hcore⟩ := square_core hn hb hs
  rcases hcert k (Finset.mem_Icc.mpr ⟨h3, hkn⟩) with hc | ⟨θ, κ, J, hθ, hJ, hκ, hε, hc⟩
  · have hN : (0 : ℝ) < ((2 * n - k - 2 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < 2 * n - k - 2 by omega)
    have := mul_lt_mul_of_pos_left (show B < b by linarith) hN
    linarith
  obtain ⟨W, hW0, hW, hbound⟩ := hcore θ κ 6 hθ hκ
  set N : ℝ := ((2 * n - k - 2 : ℕ) : ℝ) with hN
  have e : (1 : ℝ) / 4 - areaCoef 6 = 683 / 8192 := by rw [areaCoef_eq]; norm_num
  rw [e] at hW
  have hJ0 : 0 ≤ VV θ 1 := by
    have := monotone_VV θ (zero_le_one' ℝ)
    rwa [VV_zero] at this
  set XB := 4 + θ * (2 + 4 * κ ^ 2 / 3 - (N - k * (683 / 8192)) * (2 * B)) / (2 * κ) with hXB
  have hX : 4 + θ * W ≤ XB := by
    have h2 : W ≤ (2 + 4 * κ ^ 2 / 3 - (N - k * (683 / 8192)) * (2 * B)) / (2 * κ) := by
      refine hW.trans (div_le_div_of_nonneg_right ?_ (by positivity))
      have h4 := mul_le_mul_of_nonneg_left hF.le hε
      have e2 : N * (2 * b) - k * (2 * b * (683 / 8192)) =
          (N - k * (683 / 8192)) * (2 * b) := by ring
      rw [e2]; linarith
    have h3' := mul_le_mul_of_nonneg_left h2 hθ
    rw [hXB, mul_div_assoc]; linarith
  have hX0 : 0 ≤ 4 + θ * W := by
    have := mul_nonneg hθ hW0
    linarith
  have h2 : (4 + θ * W) ^ 2 ≤ XB ^ 2 := pow_le_pow_left₀ hX0 hX 2
  have h4 : 4 * VV θ 1 * (4 + θ * W) ^ 2 ≤ 4 * J * XB ^ 2 :=
    mul_le_mul (by linarith) h2 (sq_nonneg _) (by linarith)
  have hk : (0 : ℝ) < (k : ℝ) ^ 3 := by
    have : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    positivity
  have h5 := mul_lt_mul_of_pos_right hF hk
  linarith

/-- `H(n) ≤ p / q` in the trusted form. -/
theorem square_upper_of_cert {n p q : ℕ} (hn : 3 ≤ n) (hp : 0 < p) (hq : 0 < q)
    (hcert : ∀ k ∈ Finset.Icc 3 n, Cert n k ((p : ℝ) / q)) :
    LeapsInBounds.Heilbronn.SquareRadicalUpperBound n [((p : ℤ), 1)] q := by
  unfold LeapsInBounds.Heilbronn.SquareRadicalUpperBound
  rw [radical_nat]
  have hB : (0 : ℝ) < (p : ℝ) / q := by
    have h1 : (0 : ℝ) < p := by exact_mod_cast hp
    have h2 : (0 : ℝ) < q := by exact_mod_cast hq
    positivity
  exact square_upperBound_of_cert hn hB hcert

/-- The check where Trela's ear bound `32 / k³` suffices. -/
theorem cert_classical {n k : ℕ} {B : ℝ} (hε : 0 ≤ ((2 * n - k - 2 : ℕ) : ℝ) - k * (683 / 8192))
    (h : 32 ≤ B * (k : ℝ) ^ 3) : Cert n k B := by
  have hJ : VV 0 1 ≤ 1 := by
    have h1 := VV_step (θ := 0) (a := 0) (b := 1) le_rfl le_rfl zero_le_one le_rfl
    rw [VV_zero] at h1
    norm_num at h1
    exact h1
  refine Or.inr ⟨0, 1, 1, le_rfl, hJ, one_pos, hε, ?_⟩
  norm_num
  linarith

/-! ## Upper bounds for the swept angle -/

theorem swept_3_1 : VV 3 1 ≤ (48239 / 100000) := by
  have h1 := VV_step (θ := 3) (a := 0) (b := (1 / 25)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h2 := VV_step (θ := 3) (a := (1 / 25)) (b := (43 / 500)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h3 := VV_step (θ := 3) (a := (43 / 500)) (b := (137 / 1000)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h4 := VV_step (θ := 3) (a := (137 / 1000)) (b := (97 / 500)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h5 := VV_step (θ := 3) (a := (97 / 500)) (b := (129 / 500)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h6 := VV_step (θ := 3) (a := (129 / 500)) (b := (329 / 1000)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h7 := VV_step (θ := 3) (a := (329 / 1000)) (b := (41 / 100)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h8 := VV_step (θ := 3) (a := (41 / 100)) (b := (1 / 2)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h9 := VV_step (θ := 3) (a := (1 / 2)) (b := (59 / 100)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h10 := VV_step (θ := 3) (a := (59 / 100)) (b := (671 / 1000)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h11 := VV_step (θ := 3) (a := (671 / 1000)) (b := (371 / 500)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h12 := VV_step (θ := 3) (a := (371 / 500)) (b := (403 / 500)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h13 := VV_step (θ := 3) (a := (403 / 500)) (b := (863 / 1000)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h14 := VV_step (θ := 3) (a := (863 / 1000)) (b := (457 / 500)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h15 := VV_step (θ := 3) (a := (457 / 500)) (b := (24 / 25)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h16 := VV_step (θ := 3) (a := (24 / 25)) (b := 1) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  rw [VV_zero] at h1
  norm_num only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 ⊢
  linarith only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]

theorem swept_4_1 : VV 4 1 ≤ (40713 / 100000) := by
  have h1 := VV_step (θ := 4) (a := 0) (b := (37 / 1000)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h2 := VV_step (θ := 4) (a := (37 / 1000)) (b := (79 / 1000)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h3 := VV_step (θ := 4) (a := (79 / 1000)) (b := (127 / 1000)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h4 := VV_step (θ := 4) (a := (127 / 1000)) (b := (183 / 1000)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h5 := VV_step (θ := 4) (a := (183 / 1000)) (b := (247 / 1000)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h6 := VV_step (θ := 4) (a := (247 / 1000)) (b := (8 / 25)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h7 := VV_step (θ := 4) (a := (8 / 25)) (b := (101 / 250)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h8 := VV_step (θ := 4) (a := (101 / 250)) (b := (1 / 2)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h9 := VV_step (θ := 4) (a := (1 / 2)) (b := (149 / 250)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h10 := VV_step (θ := 4) (a := (149 / 250)) (b := (17 / 25)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h11 := VV_step (θ := 4) (a := (17 / 25)) (b := (753 / 1000)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h12 := VV_step (θ := 4) (a := (753 / 1000)) (b := (817 / 1000)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h13 := VV_step (θ := 4) (a := (817 / 1000)) (b := (873 / 1000)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h14 := VV_step (θ := 4) (a := (873 / 1000)) (b := (921 / 1000)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h15 := VV_step (θ := 4) (a := (921 / 1000)) (b := (963 / 1000)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h16 := VV_step (θ := 4) (a := (963 / 1000)) (b := 1) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  rw [VV_zero] at h1
  norm_num only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 ⊢
  linarith only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]

theorem swept_5_1 : VV 5 1 ≤ (7021 / 20000) := by
  have h1 := VV_step (θ := 5) (a := 0) (b := (17 / 500)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h2 := VV_step (θ := 5) (a := (17 / 500)) (b := (37 / 500)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h3 := VV_step (θ := 5) (a := (37 / 500)) (b := (3 / 25)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h4 := VV_step (θ := 5) (a := (3 / 25)) (b := (87 / 500)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h5 := VV_step (θ := 5) (a := (87 / 500)) (b := (119 / 500)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h6 := VV_step (θ := 5) (a := (119 / 500)) (b := (39 / 125)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h7 := VV_step (θ := 5) (a := (39 / 125)) (b := (399 / 1000)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h8 := VV_step (θ := 5) (a := (399 / 1000)) (b := (1 / 2)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h9 := VV_step (θ := 5) (a := (1 / 2)) (b := (601 / 1000)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h10 := VV_step (θ := 5) (a := (601 / 1000)) (b := (86 / 125)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h11 := VV_step (θ := 5) (a := (86 / 125)) (b := (381 / 500)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h12 := VV_step (θ := 5) (a := (381 / 500)) (b := (413 / 500)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h13 := VV_step (θ := 5) (a := (413 / 500)) (b := (22 / 25)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h14 := VV_step (θ := 5) (a := (22 / 25)) (b := (463 / 500)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h15 := VV_step (θ := 5) (a := (463 / 500)) (b := (483 / 500)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h16 := VV_step (θ := 5) (a := (483 / 500)) (b := 1) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  rw [VV_zero] at h1
  norm_num only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 ⊢
  linarith only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]

theorem swept_6_1 : VV 6 1 ≤ (15391 / 50000) := by
  have h1 := VV_step (θ := 6) (a := 0) (b := (4 / 125)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h2 := VV_step (θ := 6) (a := (4 / 125)) (b := (69 / 1000)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h3 := VV_step (θ := 6) (a := (69 / 1000)) (b := (57 / 500)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h4 := VV_step (θ := 6) (a := (57 / 500)) (b := (167 / 1000)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h5 := VV_step (θ := 6) (a := (167 / 1000)) (b := (23 / 100)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h6 := VV_step (θ := 6) (a := (23 / 100)) (b := (61 / 200)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h7 := VV_step (θ := 6) (a := (61 / 200)) (b := (197 / 500)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h8 := VV_step (θ := 6) (a := (197 / 500)) (b := (1 / 2)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h9 := VV_step (θ := 6) (a := (1 / 2)) (b := (303 / 500)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h10 := VV_step (θ := 6) (a := (303 / 500)) (b := (139 / 200)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h11 := VV_step (θ := 6) (a := (139 / 200)) (b := (77 / 100)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h12 := VV_step (θ := 6) (a := (77 / 100)) (b := (833 / 1000)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h13 := VV_step (θ := 6) (a := (833 / 1000)) (b := (443 / 500)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h14 := VV_step (θ := 6) (a := (443 / 500)) (b := (931 / 1000)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h15 := VV_step (θ := 6) (a := (931 / 1000)) (b := (121 / 125)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h16 := VV_step (θ := 6) (a := (121 / 125)) (b := 1) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  rw [VV_zero] at h1
  norm_num only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 ⊢
  linarith only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]

theorem swept_7_1 : VV 7 1 ≤ (6839 / 25000) := by
  have h1 := VV_step (θ := 7) (a := 0) (b := (3 / 100)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h2 := VV_step (θ := 7) (a := (3 / 100)) (b := (13 / 200)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h3 := VV_step (θ := 7) (a := (13 / 200)) (b := (27 / 250)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h4 := VV_step (θ := 7) (a := (27 / 250)) (b := (4 / 25)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h5 := VV_step (θ := 7) (a := (4 / 25)) (b := (223 / 1000)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h6 := VV_step (θ := 7) (a := (223 / 1000)) (b := (299 / 1000)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h7 := VV_step (θ := 7) (a := (299 / 1000)) (b := (39 / 100)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h8 := VV_step (θ := 7) (a := (39 / 100)) (b := (1 / 2)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h9 := VV_step (θ := 7) (a := (1 / 2)) (b := (61 / 100)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h10 := VV_step (θ := 7) (a := (61 / 100)) (b := (701 / 1000)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h11 := VV_step (θ := 7) (a := (701 / 1000)) (b := (777 / 1000)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h12 := VV_step (θ := 7) (a := (777 / 1000)) (b := (21 / 25)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h13 := VV_step (θ := 7) (a := (21 / 25)) (b := (223 / 250)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h14 := VV_step (θ := 7) (a := (223 / 250)) (b := (187 / 200)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h15 := VV_step (θ := 7) (a := (187 / 200)) (b := (97 / 100)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h16 := VV_step (θ := 7) (a := (97 / 100)) (b := 1) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  rw [VV_zero] at h1
  norm_num only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 ⊢
  linarith only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]

theorem swept_8_1 : VV 8 1 ≤ (24581 / 100000) := by
  have h1 := VV_step (θ := 8) (a := 0) (b := (7 / 250)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h2 := VV_step (θ := 8) (a := (7 / 250)) (b := (31 / 500)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h3 := VV_step (θ := 8) (a := (31 / 500)) (b := (13 / 125)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h4 := VV_step (θ := 8) (a := (13 / 125)) (b := (31 / 200)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h5 := VV_step (θ := 8) (a := (31 / 200)) (b := (217 / 1000)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h6 := VV_step (θ := 8) (a := (217 / 1000)) (b := (293 / 1000)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h7 := VV_step (θ := 8) (a := (293 / 1000)) (b := (193 / 500)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h8 := VV_step (θ := 8) (a := (193 / 500)) (b := (1 / 2)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h9 := VV_step (θ := 8) (a := (1 / 2)) (b := (307 / 500)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h10 := VV_step (θ := 8) (a := (307 / 500)) (b := (707 / 1000)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h11 := VV_step (θ := 8) (a := (707 / 1000)) (b := (783 / 1000)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h12 := VV_step (θ := 8) (a := (783 / 1000)) (b := (169 / 200)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h13 := VV_step (θ := 8) (a := (169 / 200)) (b := (112 / 125)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h14 := VV_step (θ := 8) (a := (112 / 125)) (b := (469 / 500)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h15 := VV_step (θ := 8) (a := (469 / 500)) (b := (243 / 250)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h16 := VV_step (θ := 8) (a := (243 / 250)) (b := 1) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  rw [VV_zero] at h1
  norm_num only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 ⊢
  linarith only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]

theorem swept_9_1 : VV 9 1 ≤ (22291 / 100000) := by
  have h1 := VV_step (θ := 9) (a := 0) (b := (13 / 500)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h2 := VV_step (θ := 9) (a := (13 / 500)) (b := (59 / 1000)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h3 := VV_step (θ := 9) (a := (59 / 1000)) (b := (99 / 1000)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h4 := VV_step (θ := 9) (a := (99 / 1000)) (b := (149 / 1000)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h5 := VV_step (θ := 9) (a := (149 / 1000)) (b := (211 / 1000)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h6 := VV_step (θ := 9) (a := (211 / 1000)) (b := (36 / 125)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h7 := VV_step (θ := 9) (a := (36 / 125)) (b := (383 / 1000)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h8 := VV_step (θ := 9) (a := (383 / 1000)) (b := (1 / 2)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h9 := VV_step (θ := 9) (a := (1 / 2)) (b := (617 / 1000)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h10 := VV_step (θ := 9) (a := (617 / 1000)) (b := (89 / 125)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h11 := VV_step (θ := 9) (a := (89 / 125)) (b := (789 / 1000)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h12 := VV_step (θ := 9) (a := (789 / 1000)) (b := (851 / 1000)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h13 := VV_step (θ := 9) (a := (851 / 1000)) (b := (901 / 1000)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h14 := VV_step (θ := 9) (a := (901 / 1000)) (b := (941 / 1000)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h15 := VV_step (θ := 9) (a := (941 / 1000)) (b := (487 / 500)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h16 := VV_step (θ := 9) (a := (487 / 500)) (b := 1) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  rw [VV_zero] at h1
  norm_num only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 ⊢
  linarith only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]

theorem swept_11_1 : VV 11 1 ≤ (3749 / 20000) := by
  have h1 := VV_step (θ := 11) (a := 0) (b := (3 / 125)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h2 := VV_step (θ := 11) (a := (3 / 125)) (b := (27 / 500)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h3 := VV_step (θ := 11) (a := (27 / 500)) (b := (93 / 1000)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h4 := VV_step (θ := 11) (a := (93 / 1000)) (b := (141 / 1000)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h5 := VV_step (θ := 11) (a := (141 / 1000)) (b := (101 / 500)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h6 := VV_step (θ := 11) (a := (101 / 500)) (b := (279 / 1000)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h7 := VV_step (θ := 11) (a := (279 / 1000)) (b := (377 / 1000)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h8 := VV_step (θ := 11) (a := (377 / 1000)) (b := (1 / 2)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h9 := VV_step (θ := 11) (a := (1 / 2)) (b := (623 / 1000)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h10 := VV_step (θ := 11) (a := (623 / 1000)) (b := (721 / 1000)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h11 := VV_step (θ := 11) (a := (721 / 1000)) (b := (399 / 500)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h12 := VV_step (θ := 11) (a := (399 / 500)) (b := (859 / 1000)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h13 := VV_step (θ := 11) (a := (859 / 1000)) (b := (907 / 1000)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h14 := VV_step (θ := 11) (a := (907 / 1000)) (b := (473 / 500)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h15 := VV_step (θ := 11) (a := (473 / 500)) (b := (122 / 125)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h16 := VV_step (θ := 11) (a := (122 / 125)) (b := 1) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  rw [VV_zero] at h1
  norm_num only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 ⊢
  linarith only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]

theorem swept_13_1 : VV 13 1 ≤ (16133 / 100000) := by
  have h1 := VV_step (θ := 13) (a := 0) (b := (11 / 500)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h2 := VV_step (θ := 13) (a := (11 / 500)) (b := (1 / 20)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h3 := VV_step (θ := 13) (a := (1 / 20)) (b := (87 / 1000)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h4 := VV_step (θ := 13) (a := (87 / 1000)) (b := (67 / 500)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h5 := VV_step (θ := 13) (a := (67 / 500)) (b := (97 / 500)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h6 := VV_step (θ := 13) (a := (97 / 500)) (b := (34 / 125)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h7 := VV_step (θ := 13) (a := (34 / 125)) (b := (93 / 250)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h8 := VV_step (θ := 13) (a := (93 / 250)) (b := (1 / 2)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h9 := VV_step (θ := 13) (a := (1 / 2)) (b := (157 / 250)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h10 := VV_step (θ := 13) (a := (157 / 250)) (b := (91 / 125)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h11 := VV_step (θ := 13) (a := (91 / 125)) (b := (403 / 500)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h12 := VV_step (θ := 13) (a := (403 / 500)) (b := (433 / 500)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h13 := VV_step (θ := 13) (a := (433 / 500)) (b := (913 / 1000)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h14 := VV_step (θ := 13) (a := (913 / 1000)) (b := (19 / 20)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h15 := VV_step (θ := 13) (a := (19 / 20)) (b := (489 / 500)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h16 := VV_step (θ := 13) (a := (489 / 500)) (b := 1) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  rw [VV_zero] at h1
  norm_num only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 ⊢
  linarith only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]

theorem swept_15_1 : VV 15 1 ≤ (1767 / 12500) := by
  have h1 := VV_step (θ := 15) (a := 0) (b := (1 / 50)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h2 := VV_step (θ := 15) (a := (1 / 50)) (b := (47 / 1000)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h3 := VV_step (θ := 15) (a := (47 / 1000)) (b := (41 / 500)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h4 := VV_step (θ := 15) (a := (41 / 500)) (b := (16 / 125)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h5 := VV_step (θ := 15) (a := (16 / 125)) (b := (187 / 1000)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h6 := VV_step (θ := 15) (a := (187 / 1000)) (b := (53 / 200)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h7 := VV_step (θ := 15) (a := (53 / 200)) (b := (367 / 1000)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h8 := VV_step (θ := 15) (a := (367 / 1000)) (b := (1 / 2)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h9 := VV_step (θ := 15) (a := (1 / 2)) (b := (633 / 1000)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h10 := VV_step (θ := 15) (a := (633 / 1000)) (b := (147 / 200)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h11 := VV_step (θ := 15) (a := (147 / 200)) (b := (813 / 1000)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h12 := VV_step (θ := 15) (a := (813 / 1000)) (b := (109 / 125)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h13 := VV_step (θ := 15) (a := (109 / 125)) (b := (459 / 500)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h14 := VV_step (θ := 15) (a := (459 / 500)) (b := (953 / 1000)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h15 := VV_step (θ := 15) (a := (953 / 1000)) (b := (49 / 50)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h16 := VV_step (θ := 15) (a := (49 / 50)) (b := 1) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  rw [VV_zero] at h1
  norm_num only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 ⊢
  linarith only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]

/-! ## The bounds for `n = 10` to `36` -/

/-- `H(10) ≤ 2/23`. -/
theorem square_upper_10 :
    LeapsInBounds.Heilbronn.SquareRadicalUpperBound 10 [(2, 1)] 23 := by
  refine square_upper_of_cert (p := 2) (by norm_num) (by norm_num) (by norm_num) fun k hk => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
  by_cases htri : k ≤ 6
  · left
    have : (12 : ℝ) ≤ ((2 * 10 - k - 2 : ℕ) : ℝ) := by exact_mod_cast (show 12 ≤ 2 * 10 - k - 2 by omega)
    have := mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ ((2 : ℕ) : ℝ) / ((23 : ℕ) : ℝ) by positivity)
    refine le_trans ?_ this
    norm_num
  have h3 : 7 ≤ k := by omega
  interval_cases k
  · exact Or.inr ⟨3, (3 / 8), (48239 / 100000), by norm_num, swept_3_1, by norm_num, by norm_num, by norm_num⟩
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)

/-- `H(11) ≤ 5/66`. -/
theorem square_upper_11 :
    LeapsInBounds.Heilbronn.SquareRadicalUpperBound 11 [(5, 1)] 66 := by
  refine square_upper_of_cert (p := 5) (by norm_num) (by norm_num) (by norm_num) fun k hk => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
  by_cases htri : k ≤ 6
  · left
    have : (14 : ℝ) ≤ ((2 * 11 - k - 2 : ℕ) : ℝ) := by exact_mod_cast (show 14 ≤ 2 * 11 - k - 2 by omega)
    have := mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ ((5 : ℕ) : ℝ) / ((66 : ℕ) : ℝ) by positivity)
    refine le_trans ?_ this
    norm_num
  have h3 : 7 ≤ k := by omega
  interval_cases k
  · exact Or.inr ⟨6, (3 / 10), (15391 / 50000), by norm_num, swept_6_1, by norm_num, by norm_num, by norm_num⟩
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)

/-- `H(12) ≤ 10/151`. -/
theorem square_upper_12 :
    LeapsInBounds.Heilbronn.SquareRadicalUpperBound 12 [(10, 1)] 151 := by
  refine square_upper_of_cert (p := 10) (by norm_num) (by norm_num) (by norm_num) fun k hk => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
  by_cases htri : k ≤ 6
  · left
    have : (16 : ℝ) ≤ ((2 * 12 - k - 2 : ℕ) : ℝ) := by exact_mod_cast (show 16 ≤ 2 * 12 - k - 2 by omega)
    have := mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ ((10 : ℕ) : ℝ) / ((151 : ℕ) : ℝ) by positivity)
    refine le_trans ?_ this
    norm_num
  have h3 : 7 ≤ k := by omega
  interval_cases k
  · exact Or.inr ⟨8, (13 / 50), (24581 / 100000), by norm_num, swept_8_1, by norm_num, by norm_num, by norm_num⟩
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)

/-- `H(13) ≤ 1/17`. -/
theorem square_upper_13 :
    LeapsInBounds.Heilbronn.SquareRadicalUpperBound 13 [(1, 1)] 17 := by
  refine square_upper_of_cert (p := 1) (by norm_num) (by norm_num) (by norm_num) fun k hk => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
  by_cases htri : k ≤ 7
  · left
    have : (17 : ℝ) ≤ ((2 * 13 - k - 2 : ℕ) : ℝ) := by exact_mod_cast (show 17 ≤ 2 * 13 - k - 2 by omega)
    have := mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ ((1 : ℕ) : ℝ) / ((17 : ℕ) : ℝ) by positivity)
    refine le_trans ?_ this
    norm_num
  have h3 : 8 ≤ k := by omega
  interval_cases k
  · exact Or.inr ⟨3, (77 / 200), (48239 / 100000), by norm_num, swept_3_1, by norm_num, by norm_num, by norm_num⟩
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)

/-- `H(14) ≤ 10/187`. -/
theorem square_upper_14 :
    LeapsInBounds.Heilbronn.SquareRadicalUpperBound 14 [(10, 1)] 187 := by
  refine square_upper_of_cert (p := 10) (by norm_num) (by norm_num) (by norm_num) fun k hk => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
  by_cases htri : k ≤ 7
  · left
    have : (19 : ℝ) ≤ ((2 * 14 - k - 2 : ℕ) : ℝ) := by exact_mod_cast (show 19 ≤ 2 * 14 - k - 2 by omega)
    have := mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ ((10 : ℕ) : ℝ) / ((187 : ℕ) : ℝ) by positivity)
    refine le_trans ?_ this
    norm_num
  have h3 : 8 ≤ k := by omega
  interval_cases k
  · exact Or.inr ⟨5, (33 / 100), (7021 / 20000), by norm_num, swept_5_1, by norm_num, by norm_num, by norm_num⟩
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)

/-- `H(15) ≤ 2/41`. -/
theorem square_upper_15 :
    LeapsInBounds.Heilbronn.SquareRadicalUpperBound 15 [(2, 1)] 41 := by
  refine square_upper_of_cert (p := 2) (by norm_num) (by norm_num) (by norm_num) fun k hk => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
  by_cases htri : k ≤ 7
  · left
    have : (21 : ℝ) ≤ ((2 * 15 - k - 2 : ℕ) : ℝ) := by exact_mod_cast (show 21 ≤ 2 * 15 - k - 2 by omega)
    have := mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ ((2 : ℕ) : ℝ) / ((41 : ℕ) : ℝ) by positivity)
    refine le_trans ?_ this
    norm_num
  have h3 : 8 ≤ k := by omega
  interval_cases k
  · exact Or.inr ⟨6, (29 / 100), (15391 / 50000), by norm_num, swept_6_1, by norm_num, by norm_num, by norm_num⟩
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)

/-- `H(16) ≤ 10/223`. -/
theorem square_upper_16 :
    LeapsInBounds.Heilbronn.SquareRadicalUpperBound 16 [(10, 1)] 223 := by
  refine square_upper_of_cert (p := 10) (by norm_num) (by norm_num) (by norm_num) fun k hk => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
  by_cases htri : k ≤ 7
  · left
    have : (23 : ℝ) ≤ ((2 * 16 - k - 2 : ℕ) : ℝ) := by exact_mod_cast (show 23 ≤ 2 * 16 - k - 2 by omega)
    have := mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ ((10 : ℕ) : ℝ) / ((223 : ℕ) : ℝ) by positivity)
    refine le_trans ?_ this
    norm_num
  have h3 : 8 ≤ k := by omega
  interval_cases k
  · exact Or.inr ⟨8, (51 / 200), (24581 / 100000), by norm_num, swept_8_1, by norm_num, by norm_num, by norm_num⟩
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)

/-- `H(17) ≤ 5/121`. -/
theorem square_upper_17 :
    LeapsInBounds.Heilbronn.SquareRadicalUpperBound 17 [(5, 1)] 121 := by
  refine square_upper_of_cert (p := 5) (by norm_num) (by norm_num) (by norm_num) fun k hk => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
  by_cases htri : k ≤ 7
  · left
    have : (25 : ℝ) ≤ ((2 * 17 - k - 2 : ℕ) : ℝ) := by exact_mod_cast (show 25 ≤ 2 * 17 - k - 2 by omega)
    have := mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ ((5 : ℕ) : ℝ) / ((121 : ℕ) : ℝ) by positivity)
    refine le_trans ?_ this
    norm_num
  have h3 : 8 ≤ k := by omega
  interval_cases k
  · exact Or.inr ⟨9, (23 / 100), (22291 / 100000), by norm_num, swept_9_1, by norm_num, by norm_num, by norm_num⟩
  · exact Or.inr ⟨4, (7 / 20), (40713 / 100000), by norm_num, swept_4_1, by norm_num, by norm_num, by norm_num⟩
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)

/-- `H(18) ≤ 10/261`. -/
theorem square_upper_18 :
    LeapsInBounds.Heilbronn.SquareRadicalUpperBound 18 [(10, 1)] 261 := by
  refine square_upper_of_cert (p := 10) (by norm_num) (by norm_num) (by norm_num) fun k hk => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
  by_cases htri : k ≤ 7
  · left
    have : (27 : ℝ) ≤ ((2 * 18 - k - 2 : ℕ) : ℝ) := by exact_mod_cast (show 27 ≤ 2 * 18 - k - 2 by omega)
    have := mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ ((10 : ℕ) : ℝ) / ((261 : ℕ) : ℝ) by positivity)
    refine le_trans ?_ this
    norm_num
  have h3 : 8 ≤ k := by omega
  interval_cases k
  · exact Or.inr ⟨11, (21 / 100), (3749 / 20000), by norm_num, swept_11_1, by norm_num, by norm_num, by norm_num⟩
  · exact Or.inr ⟨5, (13 / 40), (7021 / 20000), by norm_num, swept_5_1, by norm_num, by norm_num, by norm_num⟩
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)

/-- `H(19) ≤ 1/28`. -/
theorem square_upper_19 :
    LeapsInBounds.Heilbronn.SquareRadicalUpperBound 19 [(1, 1)] 28 := by
  refine square_upper_of_cert (p := 1) (by norm_num) (by norm_num) (by norm_num) fun k hk => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
  by_cases htri : k ≤ 8
  · left
    have : (28 : ℝ) ≤ ((2 * 19 - k - 2 : ℕ) : ℝ) := by exact_mod_cast (show 28 ≤ 2 * 19 - k - 2 by omega)
    have := mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ ((1 : ℕ) : ℝ) / ((28 : ℕ) : ℝ) by positivity)
    refine le_trans ?_ this
    norm_num
  have h3 : 9 ≤ k := by omega
  interval_cases k
  · exact Or.inr ⟨6, (61 / 200), (15391 / 50000), by norm_num, swept_6_1, by norm_num, by norm_num, by norm_num⟩
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)

/-- `H(20) ≤ 5/149`. -/
theorem square_upper_20 :
    LeapsInBounds.Heilbronn.SquareRadicalUpperBound 20 [(5, 1)] 149 := by
  refine square_upper_of_cert (p := 5) (by norm_num) (by norm_num) (by norm_num) fun k hk => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
  by_cases htri : k ≤ 8
  · left
    have : (30 : ℝ) ≤ ((2 * 20 - k - 2 : ℕ) : ℝ) := by exact_mod_cast (show 30 ≤ 2 * 20 - k - 2 by omega)
    have := mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ ((5 : ℕ) : ℝ) / ((149 : ℕ) : ℝ) by positivity)
    refine le_trans ?_ this
    norm_num
  have h3 : 9 ≤ k := by omega
  interval_cases k
  · exact Or.inr ⟨7, (7 / 25), (6839 / 25000), by norm_num, swept_7_1, by norm_num, by norm_num, by norm_num⟩
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)

/-- `H(21) ≤ 10/317`. -/
theorem square_upper_21 :
    LeapsInBounds.Heilbronn.SquareRadicalUpperBound 21 [(10, 1)] 317 := by
  refine square_upper_of_cert (p := 10) (by norm_num) (by norm_num) (by norm_num) fun k hk => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
  by_cases htri : k ≤ 8
  · left
    have : (32 : ℝ) ≤ ((2 * 21 - k - 2 : ℕ) : ℝ) := by exact_mod_cast (show 32 ≤ 2 * 21 - k - 2 by omega)
    have := mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ ((10 : ℕ) : ℝ) / ((317 : ℕ) : ℝ) by positivity)
    refine le_trans ?_ this
    norm_num
  have h3 : 9 ≤ k := by omega
  interval_cases k
  · exact Or.inr ⟨8, (13 / 50), (24581 / 100000), by norm_num, swept_8_1, by norm_num, by norm_num, by norm_num⟩
  · exact Or.inr ⟨4, (69 / 200), (40713 / 100000), by norm_num, swept_4_1, by norm_num, by norm_num, by norm_num⟩
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)

/-- `H(22) ≤ 5/168`. -/
theorem square_upper_22 :
    LeapsInBounds.Heilbronn.SquareRadicalUpperBound 22 [(5, 1)] 168 := by
  refine square_upper_of_cert (p := 5) (by norm_num) (by norm_num) (by norm_num) fun k hk => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
  by_cases htri : k ≤ 8
  · left
    have : (34 : ℝ) ≤ ((2 * 22 - k - 2 : ℕ) : ℝ) := by exact_mod_cast (show 34 ≤ 2 * 22 - k - 2 by omega)
    have := mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ ((5 : ℕ) : ℝ) / ((168 : ℕ) : ℝ) by positivity)
    refine le_trans ?_ this
    norm_num
  have h3 : 9 ≤ k := by omega
  interval_cases k
  · exact Or.inr ⟨9, (49 / 200), (22291 / 100000), by norm_num, swept_9_1, by norm_num, by norm_num, by norm_num⟩
  · exact Or.inr ⟨5, (33 / 100), (7021 / 20000), by norm_num, swept_5_1, by norm_num, by norm_num, by norm_num⟩
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)

/-- `H(23) ≤ 2/71`. -/
theorem square_upper_23 :
    LeapsInBounds.Heilbronn.SquareRadicalUpperBound 23 [(2, 1)] 71 := by
  refine square_upper_of_cert (p := 2) (by norm_num) (by norm_num) (by norm_num) fun k hk => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
  by_cases htri : k ≤ 8
  · left
    have : (36 : ℝ) ≤ ((2 * 23 - k - 2 : ℕ) : ℝ) := by exact_mod_cast (show 36 ≤ 2 * 23 - k - 2 by omega)
    have := mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ ((2 : ℕ) : ℝ) / ((71 : ℕ) : ℝ) by positivity)
    refine le_trans ?_ this
    norm_num
  have h3 : 9 ≤ k := by omega
  interval_cases k
  · exact Or.inr ⟨9, (23 / 100), (22291 / 100000), by norm_num, swept_9_1, by norm_num, by norm_num, by norm_num⟩
  · exact Or.inr ⟨5, (63 / 200), (7021 / 20000), by norm_num, swept_5_1, by norm_num, by norm_num, by norm_num⟩
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)

/-- `H(24) ≤ 5/187`. -/
theorem square_upper_24 :
    LeapsInBounds.Heilbronn.SquareRadicalUpperBound 24 [(5, 1)] 187 := by
  refine square_upper_of_cert (p := 5) (by norm_num) (by norm_num) (by norm_num) fun k hk => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
  by_cases htri : k ≤ 8
  · left
    have : (38 : ℝ) ≤ ((2 * 24 - k - 2 : ℕ) : ℝ) := by exact_mod_cast (show 38 ≤ 2 * 24 - k - 2 by omega)
    have := mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ ((5 : ℕ) : ℝ) / ((187 : ℕ) : ℝ) by positivity)
    refine le_trans ?_ this
    norm_num
  have h3 : 9 ≤ k := by omega
  interval_cases k
  · exact Or.inr ⟨11, (43 / 200), (3749 / 20000), by norm_num, swept_11_1, by norm_num, by norm_num, by norm_num⟩
  · exact Or.inr ⟨6, (3 / 10), (15391 / 50000), by norm_num, swept_6_1, by norm_num, by norm_num, by norm_num⟩
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)

/-- `H(25) ≤ 10/393`. -/
theorem square_upper_25 :
    LeapsInBounds.Heilbronn.SquareRadicalUpperBound 25 [(10, 1)] 393 := by
  refine square_upper_of_cert (p := 10) (by norm_num) (by norm_num) (by norm_num) fun k hk => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
  by_cases htri : k ≤ 8
  · left
    have : (40 : ℝ) ≤ ((2 * 25 - k - 2 : ℕ) : ℝ) := by exact_mod_cast (show 40 ≤ 2 * 25 - k - 2 by omega)
    have := mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ ((10 : ℕ) : ℝ) / ((393 : ℕ) : ℝ) by positivity)
    refine le_trans ?_ this
    norm_num
  have h3 : 9 ≤ k := by omega
  interval_cases k
  · exact Or.inr ⟨13, (1 / 5), (16133 / 100000), by norm_num, swept_13_1, by norm_num, by norm_num, by norm_num⟩
  · exact Or.inr ⟨7, (57 / 200), (6839 / 25000), by norm_num, swept_7_1, by norm_num, by norm_num, by norm_num⟩
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)

/-- `H(26) ≤ 10/413`. -/
theorem square_upper_26 :
    LeapsInBounds.Heilbronn.SquareRadicalUpperBound 26 [(10, 1)] 413 := by
  refine square_upper_of_cert (p := 10) (by norm_num) (by norm_num) (by norm_num) fun k hk => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
  by_cases htri : k ≤ 8
  · left
    have : (42 : ℝ) ≤ ((2 * 26 - k - 2 : ℕ) : ℝ) := by exact_mod_cast (show 42 ≤ 2 * 26 - k - 2 by omega)
    have := mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ ((10 : ℕ) : ℝ) / ((413 : ℕ) : ℝ) by positivity)
    refine le_trans ?_ this
    norm_num
  have h3 : 9 ≤ k := by omega
  interval_cases k
  · exact Or.inr ⟨13, (39 / 200), (16133 / 100000), by norm_num, swept_13_1, by norm_num, by norm_num, by norm_num⟩
  · exact Or.inr ⟨7, (7 / 25), (6839 / 25000), by norm_num, swept_7_1, by norm_num, by norm_num, by norm_num⟩
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)

/-- `H(27) ≤ 5/216`. -/
theorem square_upper_27 :
    LeapsInBounds.Heilbronn.SquareRadicalUpperBound 27 [(5, 1)] 216 := by
  refine square_upper_of_cert (p := 5) (by norm_num) (by norm_num) (by norm_num) fun k hk => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
  by_cases htri : k ≤ 8
  · left
    have : (44 : ℝ) ≤ ((2 * 27 - k - 2 : ℕ) : ℝ) := by exact_mod_cast (show 44 ≤ 2 * 27 - k - 2 by omega)
    have := mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ ((5 : ℕ) : ℝ) / ((216 : ℕ) : ℝ) by positivity)
    refine le_trans ?_ this
    norm_num
  have h3 : 9 ≤ k := by omega
  interval_cases k
  · exact Or.inr ⟨15, (9 / 50), (1767 / 12500), by norm_num, swept_15_1, by norm_num, by norm_num, by norm_num⟩
  · exact Or.inr ⟨8, (53 / 200), (24581 / 100000), by norm_num, swept_8_1, by norm_num, by norm_num, by norm_num⟩
  · exact Or.inr ⟨5, (33 / 100), (7021 / 20000), by norm_num, swept_5_1, by norm_num, by norm_num, by norm_num⟩
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)

/-- `H(28) ≤ 10/451`. -/
theorem square_upper_28 :
    LeapsInBounds.Heilbronn.SquareRadicalUpperBound 28 [(10, 1)] 451 := by
  refine square_upper_of_cert (p := 10) (by norm_num) (by norm_num) (by norm_num) fun k hk => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
  by_cases htri : k ≤ 8
  · left
    have : (46 : ℝ) ≤ ((2 * 28 - k - 2 : ℕ) : ℝ) := by exact_mod_cast (show 46 ≤ 2 * 28 - k - 2 by omega)
    have := mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ ((10 : ℕ) : ℝ) / ((451 : ℕ) : ℝ) by positivity)
    refine le_trans ?_ this
    norm_num
  have h3 : 9 ≤ k := by omega
  interval_cases k
  · exact Or.inr ⟨15, (17 / 100), (1767 / 12500), by norm_num, swept_15_1, by norm_num, by norm_num, by norm_num⟩
  · exact Or.inr ⟨8, (51 / 200), (24581 / 100000), by norm_num, swept_8_1, by norm_num, by norm_num, by norm_num⟩
  · exact Or.inr ⟨5, (63 / 200), (7021 / 20000), by norm_num, swept_5_1, by norm_num, by norm_num, by norm_num⟩
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)

/-- `H(29) ≤ 1/47`. -/
theorem square_upper_29 :
    LeapsInBounds.Heilbronn.SquareRadicalUpperBound 29 [(1, 1)] 47 := by
  refine square_upper_of_cert (p := 1) (by norm_num) (by norm_num) (by norm_num) fun k hk => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
  by_cases htri : k ≤ 9
  · left
    have : (47 : ℝ) ≤ ((2 * 29 - k - 2 : ℕ) : ℝ) := by exact_mod_cast (show 47 ≤ 2 * 29 - k - 2 by omega)
    have := mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ ((1 : ℕ) : ℝ) / ((47 : ℕ) : ℝ) by positivity)
    refine le_trans ?_ this
    norm_num
  have h3 : 10 ≤ k := by omega
  interval_cases k
  · exact Or.inr ⟨9, (6 / 25), (22291 / 100000), by norm_num, swept_9_1, by norm_num, by norm_num, by norm_num⟩
  · exact Or.inr ⟨6, (61 / 200), (15391 / 50000), by norm_num, swept_6_1, by norm_num, by norm_num, by norm_num⟩
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)

/-- `H(30) ≤ 10/489`. -/
theorem square_upper_30 :
    LeapsInBounds.Heilbronn.SquareRadicalUpperBound 30 [(10, 1)] 489 := by
  refine square_upper_of_cert (p := 10) (by norm_num) (by norm_num) (by norm_num) fun k hk => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
  by_cases htri : k ≤ 9
  · left
    have : (49 : ℝ) ≤ ((2 * 30 - k - 2 : ℕ) : ℝ) := by exact_mod_cast (show 49 ≤ 2 * 30 - k - 2 by omega)
    have := mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ ((10 : ℕ) : ℝ) / ((489 : ℕ) : ℝ) by positivity)
    refine le_trans ?_ this
    norm_num
  have h3 : 10 ≤ k := by omega
  interval_cases k
  · exact Or.inr ⟨9, (23 / 100), (22291 / 100000), by norm_num, swept_9_1, by norm_num, by norm_num, by norm_num⟩
  · exact Or.inr ⟨6, (59 / 200), (15391 / 50000), by norm_num, swept_6_1, by norm_num, by norm_num, by norm_num⟩
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)

/-- `H(31) ≤ 5/254`. -/
theorem square_upper_31 :
    LeapsInBounds.Heilbronn.SquareRadicalUpperBound 31 [(5, 1)] 254 := by
  refine square_upper_of_cert (p := 5) (by norm_num) (by norm_num) (by norm_num) fun k hk => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
  by_cases htri : k ≤ 9
  · left
    have : (51 : ℝ) ≤ ((2 * 31 - k - 2 : ℕ) : ℝ) := by exact_mod_cast (show 51 ≤ 2 * 31 - k - 2 by omega)
    have := mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ ((5 : ℕ) : ℝ) / ((254 : ℕ) : ℝ) by positivity)
    refine le_trans ?_ this
    norm_num
  have h3 : 10 ≤ k := by omega
  interval_cases k
  · exact Or.inr ⟨11, (11 / 50), (3749 / 20000), by norm_num, swept_11_1, by norm_num, by norm_num, by norm_num⟩
  · exact Or.inr ⟨7, (57 / 200), (6839 / 25000), by norm_num, swept_7_1, by norm_num, by norm_num, by norm_num⟩
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)

/-- `H(32) ≤ 10/527`. -/
theorem square_upper_32 :
    LeapsInBounds.Heilbronn.SquareRadicalUpperBound 32 [(10, 1)] 527 := by
  refine square_upper_of_cert (p := 10) (by norm_num) (by norm_num) (by norm_num) fun k hk => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
  by_cases htri : k ≤ 9
  · left
    have : (53 : ℝ) ≤ ((2 * 32 - k - 2 : ℕ) : ℝ) := by exact_mod_cast (show 53 ≤ 2 * 32 - k - 2 by omega)
    have := mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ ((10 : ℕ) : ℝ) / ((527 : ℕ) : ℝ) by positivity)
    refine le_trans ?_ this
    norm_num
  have h3 : 10 ≤ k := by omega
  interval_cases k
  · exact Or.inr ⟨11, (21 / 100), (3749 / 20000), by norm_num, swept_11_1, by norm_num, by norm_num, by norm_num⟩
  · exact Or.inr ⟨7, (11 / 40), (6839 / 25000), by norm_num, swept_7_1, by norm_num, by norm_num, by norm_num⟩
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)

/-- `H(33) ≤ 5/273`. -/
theorem square_upper_33 :
    LeapsInBounds.Heilbronn.SquareRadicalUpperBound 33 [(5, 1)] 273 := by
  refine square_upper_of_cert (p := 5) (by norm_num) (by norm_num) (by norm_num) fun k hk => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
  by_cases htri : k ≤ 9
  · left
    have : (55 : ℝ) ≤ ((2 * 33 - k - 2 : ℕ) : ℝ) := by exact_mod_cast (show 55 ≤ 2 * 33 - k - 2 by omega)
    have := mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ ((5 : ℕ) : ℝ) / ((273 : ℕ) : ℝ) by positivity)
    refine le_trans ?_ this
    norm_num
  have h3 : 10 ≤ k := by omega
  interval_cases k
  · exact Or.inr ⟨13, (1 / 5), (16133 / 100000), by norm_num, swept_13_1, by norm_num, by norm_num, by norm_num⟩
  · exact Or.inr ⟨8, (53 / 200), (24581 / 100000), by norm_num, swept_8_1, by norm_num, by norm_num, by norm_num⟩
  · exact Or.inr ⟨5, (63 / 200), (7021 / 20000), by norm_num, swept_5_1, by norm_num, by norm_num, by norm_num⟩
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)

/-- `H(34) ≤ 5/283`. -/
theorem square_upper_34 :
    LeapsInBounds.Heilbronn.SquareRadicalUpperBound 34 [(5, 1)] 283 := by
  refine square_upper_of_cert (p := 5) (by norm_num) (by norm_num) (by norm_num) fun k hk => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
  by_cases htri : k ≤ 9
  · left
    have : (57 : ℝ) ≤ ((2 * 34 - k - 2 : ℕ) : ℝ) := by exact_mod_cast (show 57 ≤ 2 * 34 - k - 2 by omega)
    have := mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ ((5 : ℕ) : ℝ) / ((283 : ℕ) : ℝ) by positivity)
    refine le_trans ?_ this
    norm_num
  have h3 : 10 ≤ k := by omega
  interval_cases k
  · exact Or.inr ⟨13, (39 / 200), (16133 / 100000), by norm_num, swept_13_1, by norm_num, by norm_num, by norm_num⟩
  · exact Or.inr ⟨8, (13 / 50), (24581 / 100000), by norm_num, swept_8_1, by norm_num, by norm_num, by norm_num⟩
  · exact Or.inr ⟨5, (31 / 100), (7021 / 20000), by norm_num, swept_5_1, by norm_num, by norm_num, by norm_num⟩
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)

/-- `H(35) ≤ 2/117`. -/
theorem square_upper_35 :
    LeapsInBounds.Heilbronn.SquareRadicalUpperBound 35 [(2, 1)] 117 := by
  refine square_upper_of_cert (p := 2) (by norm_num) (by norm_num) (by norm_num) fun k hk => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
  by_cases htri : k ≤ 9
  · left
    have : (59 : ℝ) ≤ ((2 * 35 - k - 2 : ℕ) : ℝ) := by exact_mod_cast (show 59 ≤ 2 * 35 - k - 2 by omega)
    have := mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ ((2 : ℕ) : ℝ) / ((117 : ℕ) : ℝ) by positivity)
    refine le_trans ?_ this
    norm_num
  have h3 : 10 ≤ k := by omega
  interval_cases k
  · exact Or.inr ⟨13, (37 / 200), (16133 / 100000), by norm_num, swept_13_1, by norm_num, by norm_num, by norm_num⟩
  · exact Or.inr ⟨9, (1 / 4), (22291 / 100000), by norm_num, swept_9_1, by norm_num, by norm_num, by norm_num⟩
  · exact Or.inr ⟨6, (3 / 10), (15391 / 50000), by norm_num, swept_6_1, by norm_num, by norm_num, by norm_num⟩
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)

/-- `H(36) ≤ 2/121`. -/
theorem square_upper_36 :
    LeapsInBounds.Heilbronn.SquareRadicalUpperBound 36 [(2, 1)] 121 := by
  refine square_upper_of_cert (p := 2) (by norm_num) (by norm_num) (by norm_num) fun k hk => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
  by_cases htri : k ≤ 9
  · left
    have : (61 : ℝ) ≤ ((2 * 36 - k - 2 : ℕ) : ℝ) := by exact_mod_cast (show 61 ≤ 2 * 36 - k - 2 by omega)
    have := mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ ((2 : ℕ) : ℝ) / ((121 : ℕ) : ℝ) by positivity)
    refine le_trans ?_ this
    norm_num
  have h3 : 10 ≤ k := by omega
  interval_cases k
  · exact Or.inr ⟨15, (9 / 50), (1767 / 12500), by norm_num, swept_15_1, by norm_num, by norm_num, by norm_num⟩
  · exact Or.inr ⟨9, (49 / 200), (22291 / 100000), by norm_num, swept_9_1, by norm_num, by norm_num, by norm_num⟩
  · exact Or.inr ⟨6, (59 / 200), (15391 / 50000), by norm_num, swept_6_1, by norm_num, by norm_num, by norm_num⟩
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)
  · exact cert_classical (by norm_num) (by norm_num)

end LeapsInBounds.Proofs.HeilbronnSquareAffineBounds
