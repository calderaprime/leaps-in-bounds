module

public import LeapsInBounds.Proofs.RegularWindowThreeGirth
public import LeapsInBounds.Proofs.RegularWindowManyFacts
import Mathlib.Tactic

/-!
# Regular graphs of girth at least `2k - 3`: the rows, for every defect

`Reg G d (i + 4) e` and `LongPairs G (2i + 5)`; so `k = i + 4`, and two different non-backtracking
walks with the same ends have total length at least `2k - 3`. Fix a vertex `x` and let
`f j y = walkNum G j x y`, `b y = defect G k x y`, so that `b y + 1 = f 0 y + … + f k y`.
Then `f j ≤ 1` for `j ≤ k - 2`, and the surplus `a y = (f 0 y + … + f (k-1) y) - 1` (if the sum is
not `0`) is `sA y + sB y`:

* `sA y = f (k-2) y * f (k-1) y` (the surplus of the vertices at distance `k - 2`), `alOf = ∑ sA`;
* `sB y = f (k-1) y - 1` if `f (k-2) y = 0` (distance `k - 1`), `beOf = ∑ sB`.

`key`: `∑_{w ~ v} (sA w + sB w) + sB v ≤ b v` for all `v`; summed over `v` this is `cost`:
`d (alOf + beOf) + beOf ≤ e`. `defect_le_mb`: `b v ≤ alOf + beOf + min (d - 1) slack`, where
`slack = e - d (alOf + beOf) - beOf` (`defect_le`, `defect_le_slack`). The row sums:
`∑ f j b = 0` (`j ≤ k - 4`), `∑ f (k-3) b = alOf` (`row_three`),
`alOf + 2 beOf ≤ ∑ f (k-2) b = ∑ (sA² + sB (sB + 1)) ≤ alOf² / 2 + beOf² + beOf` (the last one in
`RegularWindowManyRows2`),
`∑ f (k-1) b ≤ e + (alOf + beOf) mb` (`row_one`), and for a symmetric `M ≥ 0`
with row sums `c`: `∑_{j<k} ∑_y F j x y M y x ≤ c + ∑_y (sA y + sB y) M x y` (`row_trace`).
No cycle is ever constructed.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace LeapsInBounds.Proofs.RegularWindow

open SimpleGraph Finset LeapsInBounds.Proofs.CubicWalks LeapsInBounds.Proofs.RegularWalks
  LeapsInBounds.Proofs.RegularDefectTwo LeapsInBounds.Proofs.RegularDefectOne

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {d e i : ℕ}

variable (G) in
/-- The surplus of `y` if it is at distance `k - 2` from `x`. -/
noncomputable def sA (i : ℕ) (x y : V) : ℕ := walkNum G (i + 2) x y * walkNum G (i + 3) x y

variable (G) in
/-- The surplus of `y` if it is at distance `k - 1` from `x`. -/
noncomputable def sB (i : ℕ) (x y : V) : ℕ :=
  if walkNum G (i + 2) x y = 0 then walkNum G (i + 3) x y - 1 else 0

variable (G) in
noncomputable def alOf (i : ℕ) (x : V) : ℕ := ∑ y, sA G i x y

variable (G) in
noncomputable def beOf (i : ℕ) (x : V) : ℕ := ∑ y, sB G i x y

variable (G) in
/-- The row sum of `F (k-2) B`. -/
noncomputable def p2Of (i : ℕ) (x : V) : ℕ := ∑ y, walkNum G (i + 2) x y * defect G (i + 4) x y

omit [DecidableEq V] in
lemma sum_sq_le (f : V → ℕ) : ∑ y, f y ^ 2 ≤ (∑ y, f y) ^ 2 :=
  calc ∑ y, f y ^ 2 ≤ ∑ y, f y * ∑ z, f z := sum_le_sum fun y _ => by
        rw [pow_two]
        exact Nat.mul_le_mul_left _ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ y))
    _ = (∑ y, f y) ^ 2 := by rw [pow_two, sum_mul]

namespace Many

variable (h : Reg G d (i + 4) e) (P : LongPairs G (2 * i + 5))
include h P

/-! ### Walk numbers -/

lemma eq_zero {x y : V} {a b : ℕ} (ha : 1 ≤ walkNum G a x y) (hab : a ≠ b)
    (hs : a + b < 2 * i + 5) : walkNum G b x y = 0 := by
  by_contra c
  have := P.le_add ha (Nat.one_le_iff_ne_zero.mpr c) hab
  omega

lemma le_one {a : ℕ} (ha : a ≤ i + 2) (x y : V) : walkNum G a x y ≤ 1 := by
  by_contra c
  have := P.le_two_mul (not_le.mp c)
  omega

lemma defect_split (x y : V) : defect G (i + 4) x y + 1 = ∑ j ∈ range (i + 1), walkNum G j x y +
    walkNum G (i + 1) x y + walkNum G (i + 2) x y + walkNum G (i + 3) x y +
      walkNum G (i + 4) x y := by
  rw [← h.mult_eq_defect_add_one, mult_eq_sum_walkNum, sum_range_succ, sum_range_succ,
    sum_range_succ, sum_range_succ]

/-- No walk of length at most `k - 4` if there is another one of length at most `k`. -/
lemma low_eq_zero {x y : V} {a : ℕ} (h1 : i + 1 ≤ a) (h2 : a ≤ i + 4) (ha : 1 ≤ walkNum G a x y) :
    ∑ j ∈ range (i + 1), walkNum G j x y = 0 :=
  sum_eq_zero fun j hj => by
    rw [mem_range] at hj
    exact eq_zero h P ha (by omega) (by omega)

omit P in
lemma rec3 (x v : V) : ∑ w ∈ G.neighborFinset v, walkNum G (i + 3) x w =
    walkNum G (i + 4) x v + (d - 1) * walkNum G (i + 2) x v := by
  have := sum_walkNum_succ h.regular (i + 2) x v
  rwa [ite_eq_right (by omega)] at this

omit P in
lemma rec2 (x v : V) : ∑ w ∈ G.neighborFinset v, walkNum G (i + 2) x w =
    walkNum G (i + 3) x v + (d - 1) * walkNum G (i + 1) x v := by
  have := sum_walkNum_succ h.regular (i + 1) x v
  rwa [ite_eq_right (by omega)] at this

omit h P in
/-- A walk of length `k - 2` to `v` can be extended to all neighbours of `v` but one. -/
lemma next_walk {x v : V} (hv : 1 ≤ walkNum G (i + 2) x v) : ∃ u, G.Adj v u ∧
    1 ≤ walkNum G (i + 1) x u ∧ ∀ w, G.Adj v w → w ≠ u → 1 ≤ walkNum G (i + 3) x w := by
  obtain ⟨U, hU⟩ := card_pos.mp hv
  obtain ⟨mU, eU⟩ := mem_filter.mp hU
  obtain ⟨v', l, rfl, hl, hadj, hnb⟩ := mem_nbw_succ.mp mU
  rw [List.headD_cons] at eU
  subst eU
  have hh : l.head? = some (l.headD x) := by
    rcases l with _ | ⟨a, r⟩
    · exact absurd rfl (ne_nil_of_mem_nbw hl)
    · rfl
  refine ⟨l.headD x, hadj.symm, card_pos.mpr ⟨l, mem_filter.mpr ⟨hl, rfl⟩⟩, fun w hw hne =>
    card_pos.mpr ⟨w :: v' :: l, mem_filter.mpr ⟨mem_nbw_succ.mpr ⟨w, _, rfl, mU, hw, ?_⟩, rfl⟩⟩⟩
  rw [List.tail_cons, hh]
  exact fun c => hne (Option.some.inj c)

/-- A vertex at distance at most `k - 4` is reached once. -/
lemma defect_low {j : ℕ} (hj : j ≤ i) {x y : V} (hy : 1 ≤ walkNum G j x y) :
    defect G (i + 4) x y = 0 := by
  have D : defect G (i + 4) x y + 1 = ∑ j ∈ range (i + 5), walkNum G j x y := by
    rw [← h.mult_eq_defect_add_one, mult_eq_sum_walkNum]
  rw [sum_eq_single_of_mem j (mem_range.mpr (by omega)) fun a ha haj => by
    rw [mem_range] at ha
    exact eq_zero h P hy (Ne.symm haj) (by omega)] at D
  have := le_one h P (show j ≤ i + 2 by omega) x y
  omega

/-- `f (k-2) + f (k-1) = a + 1` where the left side is not `0`. -/
lemma s_eq (x w : V) : walkNum G (i + 2) x w + walkNum G (i + 3) x w = sA G i x w + sB G i x w +
    (if 1 ≤ walkNum G (i + 2) x w + walkNum G (i + 3) x w then 1 else 0) := by
  have l := le_one h P (le_refl (i + 2)) x w
  unfold sA sB
  rcases (show walkNum G (i + 2) x w = 0 ∨ walkNum G (i + 2) x w = 1 by omega) with c | c
  · rw [c, zero_mul, ite_eq_left rfl]
    split_ifs <;> omega
  · rw [c, one_mul, ite_eq_right one_ne_zero]
    split_ifs <;> omega

/-! ### The cost of the surplus -/

/-- **Every vertex pays for the surplus next to it.** -/
lemma key (x v : V) : ∑ w ∈ G.neighborFinset v, (sA G i x w + sB G i x w) + sB G i x v ≤
    defect G (i + 4) x v := by
  have R1 := rec3 h x v
  have R2 := rec2 h x v
  have D := defect_split h P x v
  have S := sum_congr rfl fun w (_ : w ∈ G.neighborFinset v) => s_eq h P x w
  rw [sum_add_distrib, sum_add_distrib] at S
  have a1 : ∑ w ∈ G.neighborFinset v, walkNum G (i + 2) x w ≤ ∑ w ∈ G.neighborFinset v,
      (if 1 ≤ walkNum G (i + 2) x w + walkNum G (i + 3) x w then 1 else 0) :=
    sum_le_sum fun w _ => by
      have := le_one h P (le_refl (i + 2)) x w
      split_ifs <;> omega
  have b1 : 1 ≤ ∑ w ∈ G.neighborFinset v, walkNum G (i + 3) x w → 1 ≤ ∑ w ∈ G.neighborFinset v,
      (if 1 ≤ walkNum G (i + 2) x w + walkNum G (i + 3) x w then 1 else 0) := fun hpos => by
    obtain ⟨w, hw, hw0⟩ := exists_ne_zero_of_sum_ne_zero
      (show ∑ w ∈ G.neighborFinset v, walkNum G (i + 3) x w ≠ 0 by omega)
    refine le_trans ?_ (single_le_sum (f := fun w =>
      if 1 ≤ walkNum G (i + 2) x w + walkNum G (i + 3) x w then 1 else 0)
      (fun _ _ => Nat.zero_le _) hw)
    rw [ite_eq_left (by omega)]
  have sBv : sB G i x v = if walkNum G (i + 2) x v = 0 then walkNum G (i + 3) x v - 1 else 0 := rfl
  rcases Nat.eq_zero_or_pos (walkNum G (i + 2) x v) with c | c
  · rw [c, mul_zero, add_zero] at R1
    rw [ite_eq_left c] at sBv
    rcases Nat.eq_zero_or_pos (walkNum G (i + 1) x v) with c1 | c1
    · rw [c1, mul_zero, add_zero] at R2
      rcases Nat.eq_zero_or_pos (walkNum G (i + 3) x v) with c3 | c3
      · omega
      · have l0 := low_eq_zero h P (a := i + 3) (by omega) (by omega) c3
        omega
    · have c1' : walkNum G (i + 1) x v = 1 := le_antisymm (le_one h P (by omega) x v) c1
      have c3 : walkNum G (i + 3) x v = 0 := eq_zero h P c1 (by omega) (by omega)
      have l0 := low_eq_zero h P (a := i + 1) (by omega) (by omega) c1
      rw [c1', mul_one] at R2
      omega
  · obtain ⟨u, hu, fu, nx⟩ := next_walk c
    have c1 : walkNum G (i + 1) x v = 0 := eq_zero h P c (by omega) (by omega)
    have c2 : walkNum G (i + 2) x v = 1 := le_antisymm (le_one h P le_rfl x v) c
    have l0 := low_eq_zero h P (a := i + 2) (by omega) (by omega) c
    have S3 := sum_le_sum fun w (hw : w ∈ G.neighborFinset v) =>
      show 1 ≤ (if 1 ≤ walkNum G (i + 2) x w + walkNum G (i + 3) x w then 1 else 0) +
          if w = u then 1 else 0 by
        rw [mem_neighborFinset] at hw
        by_cases c3 : w = u
        · rw [ite_eq_left c3]; omega
        · have := nx w hw c3
          rw [ite_eq_left (by omega)]; omega
    rw [sum_add_distrib, sum_const, card_neighborFinset_eq_degree, h.regular.degree_eq, smul_eq_mul,
      mul_one, sum_ite_eq', ite_eq_left ((mem_neighborFinset _ _ _).mpr hu)] at S3
    rw [c1, mul_zero, add_zero] at R2
    rw [c2, mul_one] at R1
    rw [ite_eq_right (by omega)] at sBv
    omega

/-- The sum of the left sides of `key`. -/
lemma sum_key (x : V) :
    ∑ v, (∑ w ∈ G.neighborFinset v, (sA G i x w + sB G i x w) + sB G i x v) =
      d * (alOf G i x + beOf G i x) + beOf G i x := by
  have deg : ∀ q : V → ℕ, ∑ v, ∑ w ∈ G.neighborFinset v, q w = d * ∑ w, q w := fun q => by
    have := sum_mul_nbr (G := G) (fun _ => 1) q
    simp only [one_mul, sum_const, card_neighborFinset_eq_degree, h.regular.degree_eq, smul_eq_mul,
      mul_one, ← sum_mul] at this
    rw [this, mul_comm]
  rw [sum_add_distrib, deg, sum_add_distrib]
  rfl

/-- **The cost of a row type.** -/
lemma cost (x : V) : d * (alOf G i x + beOf G i x) + beOf G i x ≤ e := by
  have := sum_le_sum fun v (_ : v ∈ univ) => key h P x v
  rw [sum_key h P, h.sum_defect] at this
  exact this

/-- An entry of a row of `B` exceeds the surplus next to it by at most the slack of the cost. -/
lemma defect_le_slack (x v : V) :
    defect G (i + 4) x v + (d * (alOf G i x + beOf G i x) + beOf G i x) ≤
      e + (alOf G i x + beOf G i x) := by
  have hb := add_sum_erase univ (defect G (i + 4) x) (mem_univ v)
  have hK := add_sum_erase univ
    (fun u => ∑ w ∈ G.neighborFinset u, (sA G i x w + sB G i x w) + sB G i x u) (mem_univ v)
  rw [h.sum_defect] at hb
  rw [sum_key h P] at hK
  have hle := sum_le_sum fun u (_ : u ∈ univ.erase v) => key h P x u
  have tot := sum_le_sum_of_subset (f := fun w => sA G i x w + sB G i x w)
    (subset_univ (insert v (G.neighborFinset v)))
  rw [sum_insert (by simp)] at tot
  have eA : ∑ w, (sA G i x w + sB G i x w) = alOf G i x + beOf G i x := by
    rw [sum_add_distrib]
    rfl
  omega

/-- **The entries of a row of `B`** are at most `alOf + beOf + d - 1`. -/
lemma defect_le (hd : 2 ≤ d) (x v : V) :
    defect G (i + 4) x v + 1 ≤ d + (alOf G i x + beOf G i x) := by
  have R1 := rec3 h x v
  have R2 := rec2 h x v
  have D := defect_split h P x v
  have S := sum_congr rfl fun w (_ : w ∈ G.neighborFinset v) => s_eq h P x w
  rw [sum_add_distrib, sum_add_distrib] at S
  have Si : ∑ w ∈ G.neighborFinset v,
      (if 1 ≤ walkNum G (i + 2) x w + walkNum G (i + 3) x w then 1 else 0) ≤ d := by
    have := sum_le_sum fun w (_ : w ∈ G.neighborFinset v) =>
      show (if 1 ≤ walkNum G (i + 2) x w + walkNum G (i + 3) x w then 1 else 0) ≤ 1 by
        split_ifs <;> omega
    rwa [sum_const, card_neighborFinset_eq_degree, h.regular.degree_eq, smul_eq_mul,
      mul_one] at this
  have Sa : ∑ w ∈ G.neighborFinset v, (sA G i x w + sB G i x w) ≤ alOf G i x + beOf G i x := by
    unfold alOf beOf
    rw [← sum_add_distrib]
    exact sum_le_sum_of_subset (subset_univ _)
  rcases Nat.eq_zero_or_pos (walkNum G (i + 2) x v) with c | c
  · rw [c, mul_zero, add_zero] at R1
    rcases Nat.eq_zero_or_pos (walkNum G (i + 1) x v) with c1 | c1
    · rw [c1, mul_zero, add_zero] at R2
      by_cases c0 : ∑ j ∈ range (i + 1), walkNum G j x v = 0
      · omega
      · obtain ⟨j, hj, hj0⟩ := exists_ne_zero_of_sum_ne_zero c0
        have := defect_low h P (Nat.lt_succ_iff.mp (mem_range.mp hj))
          (Nat.one_le_iff_ne_zero.mpr hj0)
        omega
    · have c1' : walkNum G (i + 1) x v = 1 := le_antisymm (le_one h P (by omega) x v) c1
      have c3 : walkNum G (i + 3) x v = 0 := eq_zero h P c1 (by omega) (by omega)
      have l0 := low_eq_zero h P (a := i + 1) (by omega) (by omega) c1
      rw [c1', mul_one] at R2
      omega
  · have c1 : walkNum G (i + 1) x v = 0 := eq_zero h P c (by omega) (by omega)
    have c2 : walkNum G (i + 2) x v = 1 := le_antisymm (le_one h P le_rfl x v) c
    have l0 := low_eq_zero h P (a := i + 2) (by omega) (by omega) c
    rw [c1, mul_zero, add_zero] at R2
    rw [c2, mul_one] at R1
    omega

/-- **The entries of a row of `B`** are at most `mb`. -/
lemma defect_le_mb (hd : 2 ≤ d) (x v : V) :
    defect G (i + 4) x v ≤ mb d e (alOf G i x) (beOf G i x) := by
  have h1 := defect_le h P hd x v
  have h2 := defect_le_slack h P x v
  have h3 := cost h P x
  unfold mb
  omega

/-! ### The row sums `∑_y f j y * b y` -/

/-- `∑_y f (k-3) y * f k y = ∑_y f (k-2) y * f (k-1) y`: move the last step. -/
lemma shift_three (x : V) : ∑ y, walkNum G (i + 1) x y * walkNum G (i + 4) x y =
    ∑ y, walkNum G (i + 2) x y * walkNum G (i + 3) x y := by
  have e1 := sum_mul_nbr (G := G) (walkNum G (i + 1) x) (walkNum G (i + 3) x)
  have r1 := fun v => sum_walkNum_succ h.regular i x v
  simp only [rec3 h, r1, mul_add, sum_add_distrib] at e1
  have z1 : ∑ y, walkNum G (i + 1) x y * ((d - 1) * walkNum G (i + 2) x y) = 0 :=
    sum_eq_zero fun y _ => by
      rcases Nat.eq_zero_or_pos (walkNum G (i + 1) x y) with c | c
      · rw [c, zero_mul]
      · rw [eq_zero h P (b := i + 2) c (by omega) (by omega), mul_zero, mul_zero]
  have z2 : ∑ y, walkNum G (i + 3) x y * ((if i = 0 then d else d - 1) * walkNum G i x y) = 0 :=
    sum_eq_zero fun y _ => by
      rcases Nat.eq_zero_or_pos (walkNum G (i + 3) x y) with c | c
      · rw [c, zero_mul]
      · rw [eq_zero h P (b := i) c (by omega) (by omega), mul_zero, mul_zero]
  rw [z1, z2, add_zero, add_zero] at e1
  rw [e1]
  exact sum_congr rfl fun y _ => mul_comm _ _

/-- `∑_y f (k-2) y * f k y = ∑_y f (k-1) y * (f (k-1) y - 1)`. -/
lemma shift_two (x : V) : ∑ y, walkNum G (i + 2) x y * walkNum G (i + 4) x y =
    ∑ y, walkNum G (i + 3) x y * (walkNum G (i + 3) x y - 1) := by
  have e1 := sum_mul_nbr (G := G) (walkNum G (i + 2) x) (walkNum G (i + 3) x)
  simp only [rec3 h, rec2 h, mul_add, sum_add_distrib] at e1
  have z : ∑ y, walkNum G (i + 3) x y * ((d - 1) * walkNum G (i + 1) x y) = 0 :=
    sum_eq_zero fun y _ => by
      rcases Nat.eq_zero_or_pos (walkNum G (i + 3) x y) with c | c
      · rw [c, zero_mul]
      · rw [eq_zero h P (b := i + 1) c (by omega) (by omega), mul_zero, mul_zero]
  have sq : ∑ y, walkNum G (i + 2) x y * ((d - 1) * walkNum G (i + 2) x y) =
      ∑ y, walkNum G (i + 3) x y := by
    rw [sum_walkNum, card_nbw_succ h.regular, ite_eq_right (by omega), ← sum_walkNum, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    have := le_one h P le_rfl x y
    rcases (show walkNum G (i + 2) x y = 0 ∨ walkNum G (i + 2) x y = 1 by omega) with c | c <;>
      simp [c]
  have split : ∑ y, walkNum G (i + 3) x y * walkNum G (i + 3) x y =
      ∑ y, walkNum G (i + 3) x y + ∑ y, walkNum G (i + 3) x y * (walkNum G (i + 3) x y - 1) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    rcases walkNum G (i + 3) x y with _ | n
    · rfl
    · rw [Nat.add_sub_cancel]; ring
  rw [z, sq, split, add_zero, add_comm] at e1
  exact Nat.add_left_cancel e1

/-- **`∑_y f (k-3) y * b y = alOf`.** -/
theorem row_three (x : V) :
    ∑ y, walkNum G (i + 1) x y * defect G (i + 4) x y = alOf G i x := by
  show _ = ∑ y, walkNum G (i + 2) x y * walkNum G (i + 3) x y
  rw [← shift_three h P]
  refine sum_congr rfl fun y _ => ?_
  rcases Nat.eq_zero_or_pos (walkNum G (i + 1) x y) with c | c
  · rw [c, zero_mul, zero_mul]
  · have D := defect_split h P x y
    rw [low_eq_zero h P le_rfl (by omega) c,
      eq_zero h P (b := i + 2) c (by omega) (by omega),
      eq_zero h P (b := i + 3) c (by omega) (by omega)] at D
    have := le_one h P (show i + 1 ≤ i + 2 by omega) x y
    rw [show defect G (i + 4) x y = walkNum G (i + 4) x y by omega]

lemma p2_eq (x : V) : p2Of G i x =
    alOf G i x + ∑ y, walkNum G (i + 3) x y * (walkNum G (i + 3) x y - 1) := by
  rw [← shift_two h P]
  show ∑ y, walkNum G (i + 2) x y * defect G (i + 4) x y =
    ∑ y, walkNum G (i + 2) x y * walkNum G (i + 3) x y +
      ∑ y, walkNum G (i + 2) x y * walkNum G (i + 4) x y
  rw [← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  rcases Nat.eq_zero_or_pos (walkNum G (i + 2) x y) with c | c
  · simp [c]
  · have D := defect_split h P x y
    rw [low_eq_zero h P (by omega) (by omega) c,
      eq_zero h P (b := i + 1) c (by omega) (by omega)] at D
    have := le_one h P le_rfl x y
    rw [show defect G (i + 4) x y = walkNum G (i + 3) x y + walkNum G (i + 4) x y by omega, mul_add]

lemma p2_point (x y : V) : sA G i x y + walkNum G (i + 3) x y * (walkNum G (i + 3) x y - 1) =
    sA G i x y ^ 2 + sB G i x y * (sB G i x y + 1) := by
  have l := le_one h P (le_refl (i + 2)) x y
  unfold sA sB
  rcases (show walkNum G (i + 2) x y = 0 ∨ walkNum G (i + 2) x y = 1 by omega) with c | c
  · rw [c, zero_mul, ite_eq_left rfl]
    rcases walkNum G (i + 3) x y with _ | n
    · simp
    · rw [Nat.add_sub_cancel]; ring
  · rw [c, one_mul, ite_eq_right one_ne_zero]
    rcases walkNum G (i + 3) x y with _ | n
    · simp
    · rw [Nat.add_sub_cancel]; ring

/-- **`∑_y f (k-2) y * b y = ∑ (sA² + sB (sB + 1))`.** -/
lemma p2_formula (x : V) :
    p2Of G i x = ∑ y, (sA G i x y ^ 2 + sB G i x y * (sB G i x y + 1)) := by
  rw [p2_eq h P]
  show ∑ y, sA G i x y + _ = _
  rw [← sum_add_distrib]
  exact sum_congr rfl fun y _ => p2_point h P x y

theorem p2_ge (x : V) : alOf G i x + 2 * beOf G i x ≤ p2Of G i x := by
  rw [p2_formula h P]
  unfold alOf beOf
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  have h1 := Nat.le_self_pow two_ne_zero (sA G i x y)
  have h2 := Nat.le_mul_self (sB G i x y)
  nlinarith

theorem p2_le (x : V) : p2Of G i x ≤ alOf G i x ^ 2 + beOf G i x ^ 2 + beOf G i x := by
  rw [p2_formula h P]
  have h1 := sum_sq_le (sA G i x)
  have h2 := sum_sq_le (sB G i x)
  have e1 : ∑ y, (sA G i x y ^ 2 + sB G i x y * (sB G i x y + 1)) =
      ∑ y, sA G i x y ^ 2 + ∑ y, sB G i x y ^ 2 + ∑ y, sB G i x y := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun y _ => by ring
  rw [e1]
  unfold alOf beOf
  omega

/-- **`∑_y f (k-1) y * b y ≤ e + (alOf + beOf) mb`.** -/
theorem row_one (hd : 2 ≤ d) (x : V) : ∑ y, walkNum G (i + 3) x y * defect G (i + 4) x y ≤
    e + (alOf G i x + beOf G i x) * mb d e (alOf G i x) (beOf G i x) := by
  have point : ∀ y, walkNum G (i + 3) x y * defect G (i + 4) x y ≤ defect G (i + 4) x y +
      (sA G i x y + sB G i x y) * mb d e (alOf G i x) (beOf G i x) := by
    intro y
    have s := s_eq h P x y
    have b := defect_le_mb h P hd x y
    have f3 : walkNum G (i + 3) x y ≤ 1 + (sA G i x y + sB G i x y) := by
      split_ifs at s <;> omega
    calc walkNum G (i + 3) x y * defect G (i + 4) x y
        ≤ (1 + (sA G i x y + sB G i x y)) * defect G (i + 4) x y := Nat.mul_le_mul_right _ f3
      _ = defect G (i + 4) x y + (sA G i x y + sB G i x y) * defect G (i + 4) x y := by ring
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ b) _
  have := sum_le_sum fun y (_ : y ∈ univ) => point y
  rw [sum_add_distrib, h.sum_defect, ← sum_mul, sum_add_distrib] at this
  exact this

/-! ### The sums `∑_{j<k} tr (F j M)` -/

/-- `F 0 + … + F (k-1) ≤ 1 + sA + sB`. -/
lemma low_le (x y : V) :
    ∑ j ∈ range (i + 4), walkNum G j x y ≤ 1 + (sA G i x y + sB G i x y) := by
  rw [sum_range_succ, sum_range_succ, sum_range_succ]
  have s := s_eq h P x y
  have ind : (if 1 ≤ walkNum G (i + 2) x y + walkNum G (i + 3) x y then 1 else 0) ≤ 1 := by
    split_ifs <;> omega
  by_cases c0 : ∑ j ∈ range (i + 1), walkNum G j x y = 0
  · rcases Nat.eq_zero_or_pos (walkNum G (i + 1) x y) with c1 | c1
    · omega
    · have c1' : walkNum G (i + 1) x y = 1 := le_antisymm (le_one h P (by omega) x y) c1
      have c2 : walkNum G (i + 2) x y = 0 := eq_zero h P c1 (by omega) (by omega)
      have c3 : walkNum G (i + 3) x y = 0 := eq_zero h P c1 (by omega) (by omega)
      omega
  · obtain ⟨j, hj, hj0⟩ := exists_ne_zero_of_sum_ne_zero c0
    have hj' := mem_range.mp hj
    have pj := Nat.one_le_iff_ne_zero.mpr hj0
    have rest : ∑ a ∈ range (i + 1), walkNum G a x y = walkNum G j x y :=
      sum_eq_single_of_mem j hj fun a ha haj => by
        rw [mem_range] at ha
        exact eq_zero h P pj (Ne.symm haj) (by omega)
    have := le_one h P (show j ≤ i + 2 by omega) x y
    have c1 : walkNum G (i + 1) x y = 0 := eq_zero h P pj (by omega) (by omega)
    have c2 : walkNum G (i + 2) x y = 0 := eq_zero h P pj (by omega) (by omega)
    have c3 : walkNum G (i + 3) x y = 0 := eq_zero h P pj (by omega) (by omega)
    omega

/-- One row of `∑_{j<k} F j M` for a symmetric `M ≥ 0` with row sums `c`. -/
lemma row_trace (M : Matrix V V ℝ) (nn : ∀ x y, 0 ≤ M x y) (sym : ∀ x y, M y x = M x y)
    {c : ℝ} (row : ∀ x, ∑ y, M x y = c) (x : V) :
    ∑ j ∈ range (i + 4), ∑ y, walkMat G ℝ j x y * M y x ≤
      c + ∑ y, ((sA G i x y + sB G i x y : ℕ) : ℝ) * M x y := by
  rw [sum_comm, ← row x, ← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  rw [← sum_mul, sym x y]
  simp only [walkMat, Matrix.of_apply]
  rw [← Nat.cast_sum]
  have : ((∑ j ∈ range (i + 4), walkNum G j x y : ℕ) : ℝ) ≤
      1 + ((sA G i x y + sB G i x y : ℕ) : ℝ) := by exact_mod_cast low_le h P x y
  have := mul_le_mul_of_nonneg_right this (nn x y)
  linarith

/-- The same with the surplus bounded by its sum. -/
lemma row_trace_le (M : Matrix V V ℝ) (nn : ∀ x y, 0 ≤ M x y) (sym : ∀ x y, M y x = M x y)
    {c : ℝ} (row : ∀ x, ∑ y, M x y = c) (x : V) :
    ∑ j ∈ range (i + 4), ∑ y, walkMat G ℝ j x y * M y x ≤
      c * (1 + alOf G i x + beOf G i x) := by
  refine (row_trace h P M nn sym row x).trans ?_
  have le : ∀ y, M x y ≤ c := fun y => by
    rw [← row x]; exact single_le_sum (fun z _ => nn x z) (mem_univ y)
  have this : ∑ y, ((sA G i x y + sB G i x y : ℕ) : ℝ) * M x y ≤
      ∑ y, ((sA G i x y + sB G i x y : ℕ) : ℝ) * c :=
    sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (le y) (Nat.cast_nonneg _)
  rw [← sum_mul, ← Nat.cast_sum, sum_add_distrib] at this
  have e1 : ((∑ y, sA G i x y + ∑ y, sB G i x y : ℕ) : ℝ) = (alOf G i x : ℝ) + beOf G i x :=
    Nat.cast_add _ _
  rw [e1] at this
  linarith

/-- An entry of `T` is at most `e` times the largest entry of the row of `B`. -/
lemma T_le (hd : 2 ≤ d) (x y : V) :
    Tm G (i + 4) e x y ≤ ((mb d e (alOf G i x) (beOf G i x) : ℕ) : ℝ) * e := by
  simp only [Tm, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  have h1 : (0 : ℝ) ≤ (e : ℝ) * (1 : Matrix V V ℝ) x y := by
    refine mul_nonneg (Nat.cast_nonneg _) ?_
    rw [Matrix.one_apply]; split_ifs <;> norm_num
  have h2 : ∑ z, defectMatrix G ℝ (i + 4) x z * defectMatrix G ℝ (i + 4) z y ≤
      ∑ z, ((mb d e (alOf G i x) (beOf G i x) : ℕ) : ℝ) * defectMatrix G ℝ (i + 4) z y := by
    refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_right ?_ (def_nonneg z y)
    simp only [defectMatrix, Matrix.of_apply]
    exact_mod_cast defect_le_mb h P hd x z
  rw [← mul_sum] at h2
  have h3 : ∑ z, defectMatrix G ℝ (i + 4) z y = e := by
    rw [← def_row h y]; exact sum_congr rfl fun z _ => def_symm z y
  rw [h3] at h2
  linarith

omit h P in
lemma capM_cast (al be : ℕ) : ((capM d e al be : ℤ) : ℝ) =
    ((e : ℝ) ^ 2 - e) + e * (((al : ℝ) + be) * (mb d e al be : ℕ)) := by
  unfold capM
  push_cast
  ring

/-- **One row of `∑_{j<k} F j T`.** -/
lemma row_T (hd : 2 ≤ d) (x : V) :
    ∑ j ∈ range (i + 4), ∑ y, walkMat G ℝ j x y * Tm G (i + 4) e y x ≤
      ((capM d e (alOf G i x) (beOf G i x) : ℤ) : ℝ) := by
  refine (row_trace h P _ (T_nonneg h) T_symm (T_row h) x).trans ?_
  have le : ∑ y, ((sA G i x y + sB G i x y : ℕ) : ℝ) * Tm G (i + 4) e x y ≤
      ∑ y, ((sA G i x y + sB G i x y : ℕ) : ℝ) *
        (((mb d e (alOf G i x) (beOf G i x) : ℕ) : ℝ) * e) :=
    sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (T_le h P hd x y) (Nat.cast_nonneg _)
  rw [← sum_mul, ← Nat.cast_sum, sum_add_distrib] at le
  have e1 : ((∑ y, sA G i x y + ∑ y, sB G i x y : ℕ) : ℝ) = (alOf G i x : ℝ) + beOf G i x :=
    Nat.cast_add _ _
  rw [e1] at le
  rw [capM_cast]
  linarith

end Many

end LeapsInBounds.Proofs.RegularWindow
