module

public import LeapsInBounds.Proofs.HeilbronnTriangleAffine

/-!
# Small ears of convex polygons in a square, using the area of the polygon

The square version of `Proofs/HeilbronnTriangleAffine.lean`, with four side
directions instead of three, and the Heilbronn upper bounds in the square for
`n = 10` to `36` that follow. For a strictly convex `h`-gon in the unit square
with ears at least `b` and area at least `A`, `ear_bound` gives, for `θ ≥ 0`,
`κ > 0` and every `d`,

`(2 b) h³ ≤ 4 J (4 + θ W)²`,
`W ≤ (2 + (4/3) κ² - 2 A + h 2 b (1/4 - a_d)) / (2 κ)`,

where `J = ∫₀¹ (1 + θ t (1 - t))⁻² dt`. With `θ = 0` this is `b h³ ≤ 32`,
the bound of D. Trela, *The smallest vertex triangle in a fixed polygon*,
arXiv:2611.33233, which is attained by polygons of area about `5/6`; the new
term improves it for larger polygons.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.HeilbronnSquareAffine

open LeapsInBounds.Proofs.HeilbronnHull
open LeapsInBounds.Proofs.HeilbronnHull.Point2D
open LeapsInBounds.Proofs.HeilbronnCubic
open LeapsInBounds.Proofs.HeilbronnTriangleAffine (vv VV vv_pos vv_eq monotone_VV VV_zero VV_step
  piece_ineq area area_append Piece areaCoef areaCoef_eq areaCoef_le cross_half cross_chords
  cross_add_left cross_add_right sum_increments_le)

/-! ## The side directions and cone coordinates -/

/-- The direction of side `k` of the unit square, counterclockwise, mod 4. -/
noncomputable def side (k : ℕ) : Point2D :=
  if k % 4 = 0 then mk 1 0 else if k % 4 = 1 then mk 0 1
  else if k % 4 = 2 then mk (-1) 0 else mk 0 (-1)

/-- First coordinate of `u` in the basis `side k`, `side (k + 1)`. -/
noncomputable def al (k : ℕ) (u : Point2D) : ℝ := cross u (side (k + 1))

/-- Second coordinate of `u` in the basis `side k`, `side (k + 1)`. -/
noncomputable def be (k : ℕ) (u : Point2D) : ℝ := cross (side k) u

theorem side_add_four (k : ℕ) : side (k + 4) = side k := by
  unfold side
  rw [show (k + 4) % 4 = k % 4 by omega]

theorem side_cases (k : ℕ) :
    (side k = mk 1 0 ∧ side (k + 1) = mk 0 1) ∨
    (side k = mk 0 1 ∧ side (k + 1) = mk (-1) 0) ∨
    (side k = mk (-1) 0 ∧ side (k + 1) = mk 0 (-1)) ∨
    (side k = mk 0 (-1) ∧ side (k + 1) = mk 1 0) := by
  have h : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases h with h | h | h | h
  · have h1 : (k + 1) % 4 = 1 := by omega
    left; simp [side, h, h1]
  · have h1 : (k + 1) % 4 = 2 := by omega
    right; left; simp [side, h, h1]
  · have h1 : (k + 1) % 4 = 3 := by omega
    right; right; left; simp [side, h, h1]
  · have h1 : (k + 1) % 4 = 0 := by omega
    right; right; right; simp [side, h, h1]

theorem cross_side_succ (k : ℕ) : cross (side k) (side (k + 1)) = 1 := by
  rcases side_cases k with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
    simp [h0, h1, cross]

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
  rcases side_cases k with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
    rw [h0, h1] <;> ext <;> simp [cross]

theorem cross_cone (k : ℕ) (u v : Point2D) :
    cross u v = al k u * be k v - be k u * al k v := by
  unfold al be
  rcases side_cases k with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
    rw [h0, h1] <;> simp [cross] <;> ring

/-! ## The `L¹` length, whose unit ball is the square of the side directions -/

/-- The `L¹` norm. -/
noncomputable def gau (u : Point2D) : ℝ := |u.x| + |u.y|

theorem cone_le_gau (k : ℕ) (u : Point2D) : al k u + be k u ≤ gau u := by
  unfold al be gau
  have h1 := le_abs_self u.x
  have h2 := neg_le_abs u.x
  have h3 := le_abs_self u.y
  have h4 := neg_le_abs u.y
  rcases side_cases k with ⟨h0, h5⟩ | ⟨h0, h5⟩ | ⟨h0, h5⟩ | ⟨h0, h5⟩ <;>
    rw [h0, h5] <;> simp only [cross, x_mk, y_mk] <;> linarith

theorem gau_eq {k : ℕ} {u : Point2D} (ha : 0 ≤ al k u) (hb : 0 ≤ be k u) :
    gau u = al k u + be k u := by
  refine le_antisymm ?_ (cone_le_gau k u)
  unfold al be at *
  unfold gau
  rcases side_cases k with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
    simp only [h0, h1, cross, x_mk, y_mk] at ha hb ⊢
  · rw [abs_of_nonneg (show 0 ≤ u.x by linarith), abs_of_nonneg (show 0 ≤ u.y by linarith)]
    linarith
  · rw [abs_of_nonpos (show u.x ≤ 0 by linarith), abs_of_nonneg (show 0 ≤ u.y by linarith)]
    linarith
  · rw [abs_of_nonpos (show u.x ≤ 0 by linarith), abs_of_nonpos (show u.y ≤ 0 by linarith)]
    linarith
  · rw [abs_of_nonneg (show 0 ≤ u.x by linarith), abs_of_nonpos (show u.y ≤ 0 by linarith)]
    linarith

theorem gau_add_le (u v : Point2D) : gau (u + v) ≤ gau u + gau v := by
  unfold gau
  simp only [x_add, y_add]
  linarith [abs_add_le u.x v.x, abs_add_le u.y v.y]

theorem gau_smul {c : ℝ} (hc : 0 ≤ c) (u : Point2D) : gau (c • u) = c * gau u := by
  unfold gau
  simp only [x_smul, y_smul, abs_mul, abs_of_nonneg hc]
  ring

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

/-! ## Pieces of the curve -/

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

theorem four_cones (l : List Piece) (h4 : ∀ x ∈ l, x.k < 4)
    (hs : l.Pairwise fun x y => x.k ≤ y.k) :
    l = l.filter (fun x => x.k = 0) ++ l.filter (fun x => x.k = 1) ++
      l.filter (fun x => x.k = 2) ++ l.filter (fun x => x.k = 3) := by
  have split : ∀ j : ℕ, ∀ l : List Piece, (l.Pairwise fun x y => x.k ≤ y.k) →
      l.filter (fun x => x.k < j + 1) =
        l.filter (fun x => x.k < j) ++ l.filter (fun x => x.k = j) := by
    intro j l
    induction l with
    | nil => intro _; rfl
    | cons a t ih =>
      intro hp
      obtain ⟨ha, hp'⟩ := List.pairwise_cons.mp hp
      have iht := ih hp'
      rcases lt_trichotomy a.k j with h | h | h
      · rw [List.filter_cons_of_pos (by simp; omega), List.filter_cons_of_pos (by simpa using h),
          List.filter_cons_of_neg (by simp; omega), iht, List.cons_append]
      · have e : t.filter (fun x => x.k < j) = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx
          have := ha x hx
          simp only [decide_eq_true_eq]
          omega
        rw [List.filter_cons_of_pos (by simp; omega), List.filter_cons_of_neg (by simp; omega),
          List.filter_cons_of_pos (by simpa using h), iht, e, List.nil_append, List.nil_append]
      · have e1 : t.filter (fun x => x.k < j) = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx
          have := ha x hx
          simp only [decide_eq_true_eq]
          omega
        rw [List.filter_cons_of_neg (by simp; omega), List.filter_cons_of_neg (by simp; omega),
          List.filter_cons_of_neg (by simp; omega), iht]
  have e4 : l.filter (fun x => x.k < 4) = l :=
    List.filter_eq_self.mpr fun x hx => by simpa using h4 x hx
  have e0 : l.filter (fun x => x.k < 0) = [] :=
    List.filter_eq_nil_iff.mpr fun x _ => by simp
  conv_lhs => rw [← e4, split 3 l hs, split 2 l hs, split 1 l hs, split 0 l hs, e0,
    List.nil_append]

/-- The area of a closed convex polygon with edges sorted into the four cones. -/
theorem closed_area_le (κ : ℝ) (l : List Piece) (h4 : ∀ x ∈ l, x.k < 4)
    (hmem : ∀ x ∈ l, 0 ≤ al x.k x.f ∧ 0 ≤ be x.k x.f)
    (hs : l.Pairwise fun x y => x.k ≤ y.k ∧ (x.k = y.k → 0 ≤ cross x.f y.f))
    (hsum : (l.map Piece.f).sum = 0) :
    area (l.map Piece.f) ≤ 2 * ((l.map fun x => al x.k x.f + be x.k x.f).sum / 4) ^ 2 -
      2 * κ * (l.map fun x => wgt x.k x.f).sum + 4 * κ ^ 2 / 3 := by
  have hl := four_cones l h4 (hs.imp fun h => h.1)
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
  have hlF : l = F 0 ++ F 1 ++ F 2 ++ F 3 := hl
  have hlv : l.map Piece.f = v 0 ++ v 1 ++ v 2 ++ v 3 := by
    conv_lhs => rw [hlF]
    simp only [List.map_append, hv]
  have hP : (l.map fun x => al x.k x.f + be x.k x.f).sum =
      (((v 0).map (al 0)).sum + ((v 0).map (be 0)).sum) +
        (((v 1).map (al 1)).sum + ((v 1).map (be 1)).sum) +
        (((v 2).map (al 2)).sum + ((v 2).map (be 2)).sum) +
        (((v 3).map (al 3)).sum + ((v 3).map (be 3)).sum) := by
    conv_lhs => rw [hlF]
    simp only [List.map_append, List.sum_append, hper]
  have hW : (l.map fun x => wgt x.k x.f).sum = ((v 0).map (wgt 0)).sum +
      ((v 1).map (wgt 1)).sum + ((v 2).map (wgt 2)).sum + ((v 3).map (wgt 3)).sum := by
    conv_lhs => rw [hlF]
    simp only [List.map_append, List.sum_append, hw]
  have hclosed : (v 0).sum + (v 1).sum + (v 2).sum + (v 3).sum = 0 := by
    have := hsum
    rw [hlv] at this
    simpa only [List.sum_append] using this
  rw [hlv, area_append, area_append, area_append, hP, hW]
  have h12 : cross (v 0 ++ v 1 ++ v 2).sum (v 3).sum = 0 := by
    have e : (v 3).sum = -((v 0).sum + (v 1).sum + (v 2).sum) := eq_neg_of_add_eq_zero_right hclosed
    rw [List.sum_append, List.sum_append, e]
    simp only [cross, x_neg, y_neg]; ring
  rw [h12, add_zero, List.sum_append]
  have s0 : side 0 = mk 1 0 := by simp [side]
  have s1 : side 1 = mk 0 1 := by simp [side]
  have s2 : side 2 = mk (-1) 0 := by simp [side]
  have s3 : side 3 = mk 0 (-1) := by simp [side]
  have s4 : side 4 = mk 1 0 := by simp [side]
  have e0 := hsumj 0
  have e1 := hsumj 1
  have e2 := hsumj 2
  have e3 := hsumj 3
  simp only [zero_add, Nat.reduceAdd, s0, s1, s2, s3, s4] at e0 e1 e2 e3
  set X0 := ((v 0).map (al 0)).sum
  set Y0 := ((v 0).map (be 0)).sum
  set X1 := ((v 1).map (al 1)).sum
  set Y1 := ((v 1).map (be 1)).sum
  set X2 := ((v 2).map (al 2)).sum
  set Y2 := ((v 2).map (be 2)).sum
  set X3 := ((v 3).map (al 3)).sum
  set Y3 := ((v 3).map (be 3)).sum
  have hx := congrArg Point2D.x hclosed
  have hy := congrArg Point2D.y hclosed
  rw [e0, e1, e2, e3] at hx hy
  simp only [x_add, y_add, x_smul, y_smul, x_mk, y_mk, x_zero, y_zero] at hx hy
  have h1 : Y1 = X0 + Y3 - X2 := by linarith
  have h2 : X3 = Y0 + X1 - Y2 := by linarith
  have h3 : Y3 = Y1 + X2 - X0 := by linarith
  have hcr : cross (v 0).sum (v 1).sum + cross ((v 0).sum + (v 1).sum) (v 2).sum =
      2 * (X0 + Y3) * (Y0 + X1) - X0 * Y0 - X1 * Y1 - X2 * Y2 - X3 * Y3 := by
    rw [e0, e1, e2]
    simp only [cross, x_add, y_add, x_smul, y_smul, x_mk, y_mk]
    have h4 : Y3 = Y1 + X2 - X0 := h3
    rw [h2, h4]
    ring
  have c0 := hcor 0
  have c1 := hcor 1
  have c2 := hcor 2
  have c3 := hcor 3
  have hwh : ((X0 + Y0) + (X1 + Y1) + (X2 + Y2) + (X3 + Y3)) / 4 =
      ((X0 + Y3) + (Y0 + X1)) / 2 := by rw [h2, h1]; ring
  rw [hwh]
  have hsq : (X0 + Y3) * (Y0 + X1) ≤ (((X0 + Y3) + (Y0 + X1)) / 2) ^ 2 := by
    nlinarith only [sq_nonneg ((X0 + Y3) - (Y0 + X1))]
  linarith only [hcr, c0, c1, c2, c3, hsq]

/-! ## A strictly convex polygon in the unit square -/

/-- The data of a strictly convex polygon read from a lowest vertex: its edges,
their cones, which increase, and slopes that increase within a cone. -/
structure Turning (h : ℕ) (E : ℕ → Point2D) (kap : ℕ → ℕ) : Prop where
  per : ∀ n, E (n + h) = E n
  cone : ∀ n ≤ h, 0 ≤ al (kap n) (E n) ∧ 0 ≤ be (kap n) (E n) ∧ 0 < al (kap n) (E n) + be (kap n) (E n)
  step : ∀ n < h, kap n ≤ kap (n + 1) ∧ kap (n + 1) ≤ kap n + 2
  first : kap 0 ≤ 1
  last : kap h = kap 0 + 4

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
  have s1 : side 1 = mk 0 1 := by simp [side]
  have s2 : side 2 = mk (-1) 0 := by simp [side]
  have s3 : side 3 = mk 0 (-1) := by simp [side]
  have s4 : side 4 = mk 1 0 := by simp [side]
  have a0 : ∀ u : Point2D, al 0 u = u.x := fun u => by simp [al, s1, cross]
  have b0 : ∀ u : Point2D, be 0 u = u.y := fun u => by simp [be, s0, cross]
  have a1 : ∀ u : Point2D, al 1 u = u.y := fun u => by simp [al, s2, cross]
  have b1 : ∀ u : Point2D, be 1 u = -u.x := fun u => by simp [be, s1, cross]
  have a2 : ∀ u : Point2D, al 2 u = -u.x := fun u => by simp [al, s3, cross]
  have b2 : ∀ u : Point2D, be 2 u = -u.y := fun u => by simp [be, s2, cross]
  have a3 : ∀ u : Point2D, al 3 u = -u.y := fun u => by simp [al, s4, cross]
  have b3 : ∀ u : Point2D, be 3 u = u.x := fun u => by simp [be, s3, cross]
  set base : ℕ → ℕ := fun n =>
    if n < M then (if 0 < (E n).x then 0 else 1)
    else (if (E n).x < 0 then 2 else 3) with hbase
  set kap : ℕ → ℕ := fun n => if n < h then base n else base 0 + 4 with hkap
  have hkaplt : ∀ n < h, kap n = base n := fun n hn => by simp [hkap, hn]
  have hkaph : kap h = base 0 + 4 := by simp [hkap]
  have h0M : 0 < M := by omega
  have h0h : 0 < h := by omega
  have hkap0 : kap 0 = base 0 := hkaplt 0 h0h
  have hbase0 : base 0 ≤ 1 := by
    simp only [hbase, ite_eq_left h0M]; split_ifs <;> omega
  have hbase3 : ∀ n, base n ≤ 3 := by
    intro n; simp only [hbase]; split_ifs <;> omega
  have hconeb : ∀ n < h, 0 ≤ al (base n) (E n) ∧ 0 ≤ be (base n) (E n) ∧
      0 < al (base n) (E n) + be (base n) (E n) := by
    intro n hn
    have hz := hne n
    by_cases hnM : n < M
    · have hy := hy1 n hnM
      by_cases hx : 0 < (E n).x
      · have e : base n = 0 := by simp [hbase, hnM, hx]
        rw [e, a0, b0]
        exact ⟨hx.le, hy, by linarith⟩
      · have e : base n = 1 := by simp [hbase, hnM, hx]
        rw [e, a1, b1]
        have hx' := not_lt.mp hx
        refine ⟨hy, by linarith, ?_⟩
        rcases hy.lt_or_eq with h | h
        · linarith
        · have : (E n).x ≠ 0 := fun h0 => hz ⟨h0, h.symm⟩
          have : (E n).x < 0 := lt_of_le_of_ne hx' this
          linarith
    · have hy := hy2 n (by omega) hn
      by_cases hx : (E n).x < 0
      · have e : base n = 2 := by simp [hbase, hnM, hx]
        rw [e, a2, b2]
        exact ⟨by linarith, by linarith, by linarith⟩
      · have e : base n = 3 := by simp [hbase, hnM, hx]
        rw [e, a3, b3]
        have hx' := not_lt.mp hx
        refine ⟨by linarith, hx', ?_⟩
        rcases hx'.lt_or_eq with h | h
        · linarith
        · have : (E n).y ≠ 0 := fun h0 => hz ⟨h.symm, h0⟩
          have : (E n).y < 0 := lt_of_le_of_ne hy this
          linarith
  have hEh : E h = E 0 := by simpa using hper 0
  refine ⟨s, kap, hper, ?_, ?_, by rw [hkap0]; exact hbase0, by rw [hkaph, hkap0]⟩
  · intro n hn
    rcases hn.lt_or_eq with hn | hn
    · rw [hkaplt n hn]; exact hconeb n hn
    · have e1 : ∀ u, al (base 0 + 4) u = al (base 0) u := fun u => by
        simp only [al, show base 0 + 4 + 1 = base 0 + 1 + 4 by ring, side_add_four]
      have e2 : ∀ u, be (base 0 + 4) u = be (base 0) u := fun u => by
        simp only [be, side_add_four]
      rw [hn, hkaph, rotIdx_h_eq_zero, e1, e2]
      exact hconeb 0 h0h
  · intro n hn
    rcases (show n + 1 < h ∨ n + 1 = h by omega) with hn1 | hn1
    swap
    · -- the closing turn
      have hlast : ¬ n < M := by omega
      have hy := hy2 n (by omega) hn
      have hy0 := hy1 0 h0M
      have h2 : 2 ≤ base n := by simp only [hbase, ite_eq_right hlast]; split_ifs <;> omega
      rw [hn1, hkaph, hkaplt n hn]
      refine ⟨by have := hbase3 n; omega, ?_⟩
      by_cases h01 : base 0 = 1
      swap
      · omega
      have hx0 : (E 0).x ≤ 0 := by
        by_contra hcon
        have : base 0 = 0 := by simp [hbase, h0M, not_le.mp hcon]
        omega
      have hc := hcross n
      rw [hn1, hEh, cross] at hc
      have hx : 0 < (E n).x := by
        have h1 : 0 ≤ (E n).y * (E 0).x := mul_nonneg_of_nonpos_of_nonpos hy hx0
        have h2 : 0 < (E n).x * (E 0).y := by linarith
        by_contra hcon
        have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hcon) hy0
        linarith
      have : base n = 3 := by simp [hbase, hlast, not_lt.mpr hx.le]
      omega
    · have hc := hcross n
      rw [cross] at hc
      rw [hkaplt n hn, hkaplt (n + 1) hn1]
      by_cases hnM : n + 1 < M
      · have hnM' : n < M := by omega
        have hy := hy1 n hnM'
        have hy' := hy1 (n + 1) hnM
        simp only [hbase, ite_eq_left hnM, ite_eq_left hnM']
        by_cases hx : 0 < (E n).x
        · rw [ite_eq_left hx]; split_ifs <;> omega
        by_cases hx' : 0 < (E (n + 1)).x
        swap
        · rw [ite_eq_right hx, ite_eq_right hx']; omega
        exfalso
        have h1 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hx) hy'
        have h2 := mul_nonneg hy hx'.le
        linarith
      by_cases hnM' : n < M
      · have hy := hy1 n hnM'
        have hy' := hy2 (n + 1) (by omega) hn1
        have h1 : base n ≤ 1 := by simp only [hbase, ite_eq_left hnM']; split_ifs <;> omega
        have h2 : 2 ≤ base (n + 1) := by simp only [hbase, ite_eq_right hnM]; split_ifs <;> omega
        have h3 := hbase3 (n + 1)
        refine ⟨by omega, ?_⟩
        by_contra hcon
        have e0 : base n = 0 := by omega
        have e3 : base (n + 1) = 3 := by omega
        have hx : 0 < (E n).x := by
          by_contra h
          simp [hbase, hnM', h] at e0
        have hx' : 0 ≤ (E (n + 1)).x := by
          by_contra h
          simp [hbase, hnM, not_le.mp h] at e3
        have h4 := mul_nonpos_of_nonneg_of_nonpos hx.le hy'
        have h5 := mul_nonneg hy hx'
        linarith
      have hy := hy2 n (by omega) hn
      have hy' := hy2 (n + 1) (by omega) hn1
      simp only [hbase, ite_eq_right hnM, ite_eq_right hnM']
      by_cases hx : (E n).x < 0
      · rw [ite_eq_left hx]; split_ifs <;> omega
      by_cases hx' : (E (n + 1)).x < 0
      swap
      · rw [ite_eq_right hx, ite_eq_right hx']; omega
      exfalso
      have h1 := mul_nonpos_of_nonneg_of_nonpos (not_lt.mp hx) hy'
      have h2 := mul_nonneg_of_nonpos_of_nonpos hy hx'.le
      linarith

/-! ## The closed curve and the bound -/

/-- The bound for a closed curve: pieces sorted by direction over one full turn. -/
theorem curve_bound {θ m : ℝ} (_hθ : 0 ≤ θ)
    {l : List Piece} {k0 h : ℕ} {t0 : ℝ} (hk0 : k0 ≤ 1) (ht0 : 0 ≤ t0) (ht1 : t0 ≤ 1) {s : Point2D}
    {G A κ : ℝ} (hκ : 0 < κ)
    (hrun : ∀ lam : ℝ, 0 < lam →
      Run θ lam m l k0 (k0 + 4) (k0 + t0) (k0 + t0 + 4) h s G)
    (hs : s = 0) (hG : G ≤ 4) (hA : A ≤ area (l.map Piece.f)) :
    0 ≤ (l.map fun x => wgt x.k x.f).sum ∧
      (l.map fun x => wgt x.k x.f).sum ≤ (2 + 4 * κ ^ 2 / 3 - A) / (2 * κ) ∧
      ∀ lam : ℝ, 0 < lam → 3 * m * h ≤
        2 * lam * (4 + θ * (l.map fun x => wgt x.k x.f).sum) +
          4 * VV θ 1 / lam ^ 2 := by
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
  have hP4 : P ≤ 4 := hrun1.perim.trans hG
  have hsum : (l.map Piece.f).sum = 0 := hrun1.sum.trans hs
  refine ⟨hW0, ?_, ?_⟩
  · -- the area: rotate the list so that the cones are 0, 1, 2
    have htw : ∀ (l : List Piece), (l.Pairwise fun x y => x.k ≤ y.k) →
        ∀ x ∈ l.dropWhile (fun x => x.k < 4), 4 ≤ x.k := by
      intro l
      induction l with
      | nil => simp
      | cons a t ih =>
        intro hp x hx
        obtain ⟨ha, hp'⟩ := List.pairwise_cons.mp hp
        by_cases h : a.k < 4
        · rw [List.dropWhile_cons_of_pos (by simpa using h)] at hx
          exact ih hp' x hx
        · rw [List.dropWhile_cons_of_neg (by simpa using h)] at hx
          rcases List.mem_cons.mp hx with rfl | hx
          · omega
          · have := ha x hx; omega
    set lo := l.takeWhile (fun x => x.k < 4) with hlo
    set hi := l.dropWhile (fun x => x.k < 4) with hhi
    have hsplit : lo ++ hi = l := List.takeWhile_append_dropWhile
    have hlo3 : ∀ x ∈ lo, x.k < 4 := fun x hx => by simpa using List.mem_takeWhile_imp hx
    have hhi3 : ∀ x ∈ hi, 4 ≤ x.k := htw l (hrun1.sorted.imp fun h => h.2)
    have hlol : ∀ x ∈ lo, x ∈ l := fun x hx => by
      rw [← hsplit]; exact List.mem_append_left _ hx
    have hhil : ∀ x ∈ hi, x ∈ l := fun x hx => by
      rw [← hsplit]; exact List.mem_append_right _ hx
    set shift : Piece → Piece := fun x => ⟨x.k - 4, x.f, x.lo - 4, x.hi - 4, x.τ⟩ with hshift
    have hsh : ∀ x ∈ hi, ∀ u, al (x.k - 4) u = al x.k u ∧ be (x.k - 4) u = be x.k u ∧
        pos (x.k - 4) u = pos x.k u ∧ wgt (x.k - 4) u = wgt x.k u := by
      intro x hx u
      have h3 := hhi3 x hx
      have e1 : al (x.k - 4) u = al x.k u := by
        unfold al
        rw [← side_add_four (x.k - 4 + 1), show x.k - 4 + 1 + 4 = x.k + 1 by omega]
      have e2 : be (x.k - 4) u = be x.k u := by
        unfold be
        rw [← side_add_four (x.k - 4), show x.k - 4 + 4 = x.k by omega]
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
    have h3' : ∀ x ∈ l', x.k < 4 := by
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
        have hxk : x.k ≤ k0 + 4 := rx.2.1
        have hyk : k0 ≤ y.k := ry.1
        refine ⟨by simp only [hshift]; omega, fun hk => ?_⟩
        simp only [hshift] at hk ⊢
        have ex : x.k = k0 + 4 := by omega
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
        have e1 : (x.k : ℝ) = k0 + 4 := by exact_mod_cast ex
        have e2 : (y.k : ℝ) = k0 := by exact_mod_cast ey
        have h3 := rx.2.2.2
        have h4 := ry.2.2.1
        rw [ep]
        linarith
    have h := closed_area_le κ l' h3' hmem' hsorted hsum'
    rw [harea, hPP, hWW] at h
    have h1 : (P / 4) ^ 2 ≤ 1 := by
      have : P / 4 ≤ 1 := by linarith
      exact pow_le_one₀ (by positivity) this
    rw [le_div_iff₀ (by positivity)]
    linarith
  · -- the sum of the inequalities of the pieces
    intro lam hlam
    have hrun' := hrun lam hlam
    have hgood := hrun'.good
    set Ψ : ℝ → ℝ := fun z => ∑ j ∈ Finset.range 8, VV θ (max 0 (min 1 (z - j))) with hΨ
    have hΨm : Monotone Ψ := by
      intro a b hab
      refine Finset.sum_le_sum fun j _ => ?_
      have hm : ∀ z : ℝ, max 0 (min 1 (z - j)) ∈ Set.Icc (0 : ℝ) 1 := fun z =>
        ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      exact monotone_VV θ (max_le_max le_rfl (min_le_min le_rfl (by linarith)))
    set J := VV θ 1 with hJ
    have hΨv : ∀ k : ℕ, k < 8 → ∀ z : ℝ, (k : ℝ) ≤ z → z ≤ k + 1 →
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
      have e : ∀ j ∈ Finset.range 8, VV θ (max 0 (min 1 (z - j))) =
          (if j < k then J else 0) + (if j = k then VV θ (z - k) else 0) := by
        intro j _
        rcases lt_trichotomy j k with h | h | h
        · rw [hbig j h, ite_eq_left h, ite_eq_right h.ne, add_zero]
        · rw [h, hmid, ite_eq_right (lt_irrefl k), ite_eq_left rfl, zero_add]
        · rw [hsmall j h, ite_eq_right (by omega), ite_eq_right h.ne', add_zero]
      simp only [hΨ]
      rw [Finset.sum_congr rfl e, Finset.sum_add_distrib]
      interval_cases k <;> simp [Finset.sum_range_succ] <;> ring
    have hk6 : ∀ x ∈ l, x.k < 8 := fun x hx => by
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
    have htel : (l.map fun x => Ψ x.hi - Ψ x.lo).sum ≤ 4 * J := by
      have h1 := sum_increments_le Ψ hΨm l (k0 + t0) (k0 + t0 + 4) (by linarith)
        (fun x hx => ⟨(hrun'.range x hx).2.2.1, (hgood x hx).lo_le, (hrun'.range x hx).2.2.2⟩)
        (hrun'.sorted.imp fun h => h.1)
      have e1 := hΨv k0 (by omega) (k0 + t0) (by linarith) (by linarith)
      have e2 := hΨv (k0 + 4) (by omega) (k0 + t0 + 4) (by push_cast; linarith)
        (by push_cast; linarith)
      have e3 : (k0 : ℝ) + t0 + 4 - ((k0 + 4 : ℕ) : ℝ) = k0 + t0 - k0 := by push_cast; ring
      rw [e1, e2, e3] at h1
      push_cast at h1
      linarith
    rw [hL, hR] at hsl
    have h1 : (l.map fun x => Ψ x.hi - Ψ x.lo).sum / lam ^ 2 ≤ 4 * J / lam ^ 2 :=
      div_le_div_of_nonneg_right htel (sq_nonneg _)
    have h2 : 2 * lam * P ≤ 2 * lam * 4 := mul_le_mul_of_nonneg_left hP4 (by positivity)
    linarith

/-- **The ear bound that uses the area.** A strictly convex `h`-gon in the unit
triangle, with all ears at least `m³` and twice its area at least `A` (both as
fractions of the triangle's area). -/
theorem ear_bound {h : ℕ} [NeZero h] (hh : 3 ≤ h) {V : Fin h → Point2D}
    (hV : StrictlyConvexSeq V)
    (hT : ∀ i, V i ∈ LeapsInBounds.Proofs.HeilbronnHull.Heilbronn.unitSquare)
    {m : ℝ} (hm : 0 < m) (hear : ∀ i : Fin h, m ^ 3 ≤ orient (V i) (V (i + 1)) (V (i + 1 + 1)))
    {θ κ : ℝ} (hθ : 0 ≤ θ) (hκ : 0 < κ) (d : ℕ)
    {A : ℝ} (hA : ∀ s : Fin h, A ≤ ∑ n ∈ Finset.range h,
      orient (rotSeq V s 0) (rotSeq V s n) (rotSeq V s (n + 1))) :
    ∃ W : ℝ, 0 ≤ W ∧
      W ≤ (2 + 4 * κ ^ 2 / 3 - (A - h * (m ^ 3 * (1 / 4 - areaCoef d)))) / (2 * κ) ∧
      (m * h) ^ 3 ≤ 4 * VV θ 1 * (4 + θ * W) ^ 2 := by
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
  have hTh : T h = T 0 + 4 := by
    have e1 : al (kap 0 + 4) (E 0) = al (kap 0) (E 0) := by
      simp only [al, show kap 0 + 4 + 1 = kap 0 + 1 + 4 by ring, side_add_four]
    have e2 : be (kap 0 + 4) (E 0) = be (kap 0) (E 0) := by simp only [be, side_add_four]
    simp only [hTdef, ht.last, hEh, pos, e1, e2]
    push_cast; ring
  obtain ⟨a0, b0, g0⟩ := ht.cone 0 (by omega)
  have p0 := pos_mem a0 b0 g0
  have hrunh : ∀ lam : ℝ, 0 < lam →
      Run θ lam m (chain h) (kap 0) (kap 0 + 4) (kap 0 + t0) (kap 0 + t0 + 4) h 0
        (∑ i ∈ Finset.range h, gau (E i)) := by
    intro lam hlam
    have h1 := (hchain lam hlam h le_rfl).1
    rw [hEsum, hψh, hEh, hr'h, ht.last, hTh] at h1
    have e1 : (0 : Point2D) - ψ 0 + ψ 0 = 0 := by abel
    have e2 : ∑ i ∈ Finset.range h, gau (E i) - r' 0 * gau (E 0) + r' 0 * gau (E 0) =
        ∑ i ∈ Finset.range h, gau (E i) := by ring
    rw [e1, e2] at h1
    exact h1
  have hper : ∑ i ∈ Finset.range h, gau (E i) ≤ 4 := by
    have h1 := l1_perimeter_le hh hV (x₀ := 0) (y₀ := 0) (w := 1) (h := 1) fun i => by
      obtain ⟨p1, p2, p3, p4⟩ := hT i
      rw [zero_add]
      exact ⟨p1, p2, p3, p4⟩
    have h2 : ∑ i ∈ Finset.range h, gau (E i) = ∑ i : Fin h, l1 (V (i + 1) - V i) := by
      have h3 : ∑ i : Fin h, l1 (edgeVec V (i + s)) = ∑ i : Fin h, l1 (edgeVec V i) :=
        Fintype.sum_equiv (Equiv.addRight s) _ _ (fun _ => rfl)
      change _ = ∑ i : Fin h, l1 (edgeVec V i)
      rw [← h3, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hE, rotIdx_fin_eq]
      rfl
    rw [h2]
    linarith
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
  set X := 4 + θ * W with hX
  have hXpos : 0 < X := by
    have := mul_nonneg hθ hW0
    linarith
  have hhpos : (0 : ℝ) < h := by exact_mod_cast h0h
  have hmh : 0 < m * h := mul_pos hm hhpos
  have h1 := hineq (m * h / X) (div_pos hmh hXpos)
  have e1 : 2 * (m * h / X) * X = 2 * (m * h) := by
    field_simp
  have e2 : 4 * VV θ 1 / (m * h / X) ^ 2 =
      4 * VV θ 1 * X ^ 2 / (m * h) ^ 2 := by
    have := hXpos.ne'
    have := hmh.ne'
    field_simp
  rw [e1, e2] at h1
  have h2 : m * h ≤ 4 * VV θ 1 * X ^ 2 / (m * h) ^ 2 := by linarith
  rw [le_div_iff₀ (by positivity)] at h2
  calc (m * h) ^ 3 = m * h * (m * h) ^ 2 := by ring
    _ ≤ 4 * VV θ 1 * X ^ 2 := h2

end LeapsInBounds.Proofs.HeilbronnSquareAffine
