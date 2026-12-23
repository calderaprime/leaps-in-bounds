module

public import LeapsInBounds.Proofs.RegularWindowThreeGirth
import Mathlib.Tactic

/-!
# Regular graphs of defect at most `2d + 1`: the rows

`Reg G d (i + 4) e` with `d ≥ 3`, `e ≤ 2d + 1`; so `k = i + 4`. Fix a vertex `x` and let
`f j y = walkNum G j x y`, `b y = defect G k x y`, so that `b y + 1 = f 0 y + … + f k y`. By the
girth two of the walks counted here have total length at least `2k - 3 = 2i + 5`, and
`f 0 y + … + f (k-1) y ≤ 2` (`mult_le_two`). Two kinds of `y` have the value `2`:

* `qA y = 1`: `f (k-1) y = 2` (`y` is opposite to `x` on a cycle of length `2k - 2`);
* `qB y = 1`: `f (k-2) y = f (k-1) y = 1` (the same for a cycle of length `2k - 3`).

`key`: `∑_{w ~ v} (qA w + qB w) + qA v ≤ b v` for all `v`. Summed over `v` this is
`d (∑ qA + ∑ qB) + ∑ qA ≤ e`. So `∑ qA + ∑ qB ≤ 2` and `∑ qA ≤ 1`; and `∑ qB ≠ 1` (`qB_pair`).
Hence there are three types of rows: `(∑ qA, ∑ qB) = (0, 0), (1, 0), (0, 2)`; `ant` is `∑ qA` and
`twin` is `∑ qB / 2`. The sums `∑_y f j y * b y` follow from
`∑_{w ~ y} f (j+1) w = f (j+2) y + (d-1) f j y`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace LeapsInBounds.Proofs.RegularWindow

open SimpleGraph Finset LeapsInBounds.Proofs.CubicWalks LeapsInBounds.Proofs.RegularWalks
  LeapsInBounds.Proofs.RegularDefectTwo LeapsInBounds.Proofs.RegularDefectOne

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {d e i : ℕ}

variable (G) in
/-- `y` is reached by two walks of length `k - 1`. -/
noncomputable def qA (i : ℕ) (x y : V) : ℕ := if 2 ≤ walkNum G (i + 3) x y then 1 else 0

variable (G) in
/-- `y` is reached by walks of lengths `k - 2` and `k - 1`. -/
noncomputable def qB (i : ℕ) (x y : V) : ℕ :=
  if 1 ≤ walkNum G (i + 2) x y ∧ 1 ≤ walkNum G (i + 3) x y then 1 else 0

variable (G) in
/-- Half the number of vertices reached by walks of lengths `k - 2` and `k - 1`. -/
noncomputable def twin (i : ℕ) (x : V) : ℕ := (∑ y, qB G i x y) / 2

namespace Three

variable (h : Reg G d (i + 4) e) (hd : 3 ≤ d) (he : e ≤ 2 * d + 1)
include h hd he

/-! ### Walk numbers -/

lemma long : LongPairs G (2 * i + 5) := by
  have := h.longPairs3 hd (by omega) he
  rwa [show 2 * (i + 4) - 3 = 2 * i + 5 by omega] at this

lemma add_ge {x y : V} {a b : ℕ} (ha : 1 ≤ walkNum G a x y) (hb : 1 ≤ walkNum G b x y)
    (hab : a ≠ b) : 2 * i + 5 ≤ a + b := (long h hd he).le_add ha hb hab

lemma eq_zero {x y : V} {a b : ℕ} (ha : 1 ≤ walkNum G a x y) (hab : a ≠ b)
    (hs : a + b < 2 * i + 5) : walkNum G b x y = 0 := by
  by_contra c
  have := add_ge h hd he ha (Nat.one_le_iff_ne_zero.mpr c) hab
  omega

lemma le_one {a : ℕ} (ha : a ≤ i + 2) (x y : V) : walkNum G a x y ≤ 1 := by
  by_contra c
  have := (long h hd he).le_two_mul (not_le.mp c)
  omega

lemma top_le (x y : V) :
    walkNum G (i + 1) x y + walkNum G (i + 2) x y + walkNum G (i + 3) x y ≤ 2 := by
  have := mult_le_two h hd (by omega) he x y
  rw [mult_eq_sum_walkNum, show i + 4 - 1 + 1 = i + 4 by omega, sum_range_succ, sum_range_succ,
    sum_range_succ] at this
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
    exact eq_zero h hd he ha (by omega) (by omega)

omit hd he in
lemma rec3 (x v : V) : ∑ w ∈ G.neighborFinset v, walkNum G (i + 3) x w =
    walkNum G (i + 4) x v + (d - 1) * walkNum G (i + 2) x v := by
  have := sum_walkNum_succ h.regular (i + 2) x v
  rwa [ite_eq_right (by omega)] at this

omit hd he in
lemma rec2 (x v : V) : ∑ w ∈ G.neighborFinset v, walkNum G (i + 2) x w =
    walkNum G (i + 3) x v + (d - 1) * walkNum G (i + 1) x v := by
  have := sum_walkNum_succ h.regular (i + 1) x v
  rwa [ite_eq_right (by omega)] at this

omit h hd he in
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

/-! ### The types of rows -/

lemma qA_le (x w : V) : qA G i x w * 2 + qB G i x w ≤ walkNum G (i + 3) x w := by
  have := top_le h hd he x w
  unfold qA qB
  split_ifs <;> omega

omit h hd he in
lemma qB_le (x w : V) : qB G i x w ≤ walkNum G (i + 2) x w := by
  unfold qB
  split_ifs <;> omega

/-- **The cost of the vertices reached twice.** -/
lemma key (x v : V) : ∑ w ∈ G.neighborFinset v, qA G i x w + ∑ w ∈ G.neighborFinset v, qB G i x w +
    qA G i x v ≤ defect G (i + 4) x v := by
  have R1 := rec3 h x v
  have R2 := rec2 h x v
  have D := defect_split h hd he x v
  have T := top_le h hd he x v
  have S1 := sum_le_sum fun w (_ : w ∈ G.neighborFinset v) => qA_le h hd he x w
  have S2 := sum_le_sum fun w (_ : w ∈ G.neighborFinset v) => qB_le (G := G) (i := i) x w
  rw [sum_add_distrib, ← sum_mul] at S1
  have qv : qA G i x v = 0 ∨ (qA G i x v = 1 ∧ 2 ≤ walkNum G (i + 3) x v) := by
    unfold qA; split_ifs with c
    · exact Or.inr ⟨rfl, c⟩
    · exact Or.inl rfl
  rcases Nat.eq_zero_or_pos (walkNum G (i + 2) x v) with c | c
  · rw [c, mul_zero, add_zero] at R1
    rcases Nat.eq_zero_or_pos (walkNum G (i + 1) x v) with c1 | c1
    · rw [c1, mul_zero, add_zero] at R2
      omega
    · omega
  · obtain ⟨u, hu, fu, nx⟩ := next_walk c
    have c1 : walkNum G (i + 1) x v = 0 := eq_zero h hd he c (by omega) (by omega)
    have c2 : walkNum G (i + 2) x v = 1 := le_antisymm (le_one h hd he le_rfl x v) c
    have zu : walkNum G (i + 3) x u = 0 := eq_zero h hd he fu (by omega) (by omega)
    have S3 := sum_le_sum fun w (hw : w ∈ G.neighborFinset v) =>
      show 1 + qA G i x w ≤ walkNum G (i + 3) x w + if w = u then 1 else 0 by
        rw [mem_neighborFinset] at hw
        by_cases c3 : w = u
        · rw [c3, ite_eq_left rfl, zu]; unfold qA; rw [zu]; simp
        · have := nx w hw c3
          rw [ite_eq_right c3]; unfold qA; split_ifs <;> omega
    rw [sum_add_distrib, sum_add_distrib, sum_const, card_neighborFinset_eq_degree,
      h.regular.degree_eq, smul_eq_mul, mul_one, sum_ite_eq',
      ite_eq_left ((mem_neighborFinset _ _ _).mpr hu)] at S3
    rw [c1, mul_zero, add_zero] at R2
    rw [c2, mul_one] at R1
    omega

omit h hd he in
lemma ant_eq (x : V) : ant G (i + 4) x = ∑ y, qA G i x y := by
  rw [ant, card_filter]; rfl

lemma total (x : V) : d * (ant G (i + 4) x + ∑ y, qB G i x y) + ant G (i + 4) x ≤ e := by
  have deg : ∀ q : V → ℕ, ∑ v, ∑ w ∈ G.neighborFinset v, q w = d * ∑ w, q w := fun q => by
    have := sum_mul_nbr (G := G) (fun _ => 1) q
    simp only [one_mul, sum_const, card_neighborFinset_eq_degree, h.regular.degree_eq, smul_eq_mul,
      mul_one, ← sum_mul] at this
    rw [this, mul_comm]
  have := sum_le_sum fun v (_ : v ∈ univ) => key h hd he x v
  rw [sum_add_distrib, sum_add_distrib, deg, deg, h.sum_defect, ← ant_eq] at this
  rw [mul_add]
  exact this

/-- The vertices with `qB = 1` come in pairs. -/
lemma qB_pair (x : V) (h1 : 1 ≤ ∑ y, qB G i x y) : 2 ≤ ∑ y, qB G i x y := by
  have ex : ∃ p, 1 ≤ walkNum G (i + 2) x p ∧ 1 ≤ walkNum G (i + 3) x p := by
    by_contra c
    push Not at c
    have : ∑ y, qB G i x y = 0 := sum_eq_zero fun y _ => by
      unfold qB; rw [ite_eq_right]; rintro ⟨a, b⟩
      have := c y a; omega
    omega
  obtain ⟨p, p2, p3⟩ := ex
  obtain ⟨u, -, fu, nx⟩ := next_walk p2
  have R2 := rec2 h x p
  rw [eq_zero h hd he (b := i + 1) p2 (by omega) (by omega), mul_zero, add_zero] at R2
  obtain ⟨w, hw, hw0⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ w ∈ G.neighborFinset p,
    walkNum G (i + 2) x w ≠ 0 by omega)
  rw [mem_neighborFinset] at hw
  have w2 : 1 ≤ walkNum G (i + 2) x w := Nat.one_le_iff_ne_zero.mpr hw0
  have w3 : 1 ≤ walkNum G (i + 3) x w := nx w hw fun c => by
    have := eq_zero h hd he (b := i + 2) fu (by omega) (by omega)
    rw [← c] at this; omega
  have := sum_le_sum_of_subset (f := qB G i x) (subset_univ ({p, w} : Finset V))
  rw [sum_pair hw.ne] at this
  have a : qB G i x p = 1 := ite_eq_left ⟨p2, p3⟩
  have b : qB G i x w = 1 := ite_eq_left ⟨w2, w3⟩
  omega

/-- **Three types of rows.** -/
lemma types (x : V) : ∑ y, qB G i x y = 2 * twin G i x ∧ ant G (i + 4) x + twin G i x ≤ 1 := by
  have T := total h hd he x
  have P := qB_pair h hd he x
  unfold twin
  set r := ant G (i + 4) x
  set t := ∑ y, qB G i x y
  have rt : r + t ≤ 2 := by
    by_contra c
    have := Nat.mul_le_mul_left d (show 3 ≤ r + t by omega)
    omega
  have r1 : r ≤ 1 := by
    by_contra c
    have := Nat.mul_le_mul_left d (show 2 ≤ r + t by omega)
    omega
  omega

/-! ### The row sums `∑_y f j y * b y` -/

/-- A vertex at distance at most `k - 4` is reached once. -/
lemma defect_low {j : ℕ} (hj : j ≤ i) {x y : V} (hy : 1 ≤ walkNum G j x y) :
    defect G (i + 4) x y = 0 := by
  have D : defect G (i + 4) x y + 1 = ∑ j ∈ range (i + 5), walkNum G j x y := by
    rw [← h.mult_eq_defect_add_one, mult_eq_sum_walkNum]
  rw [sum_eq_single_of_mem j (mem_range.mpr (by omega)) fun a ha haj => by
    rw [mem_range] at ha
    exact eq_zero h hd he hy (Ne.symm haj) (by omega)] at D
  have := le_one h hd he (show j ≤ i + 2 by omega) x y
  omega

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
      · rw [eq_zero h hd he (b := i + 2) c (by omega) (by omega), mul_zero, mul_zero]
  have z2 : ∑ y, walkNum G (i + 3) x y * ((if i = 0 then d else d - 1) * walkNum G i x y) = 0 :=
    sum_eq_zero fun y _ => by
      rcases Nat.eq_zero_or_pos (walkNum G (i + 3) x y) with c | c
      · rw [c, zero_mul]
      · rw [eq_zero h hd he (b := i) c (by omega) (by omega), mul_zero, mul_zero]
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
      · rw [eq_zero h hd he (b := i + 1) c (by omega) (by omega), mul_zero, mul_zero]
  have sq : ∑ y, walkNum G (i + 2) x y * ((d - 1) * walkNum G (i + 2) x y) =
      ∑ y, walkNum G (i + 3) x y := by
    rw [sum_walkNum, card_nbw_succ h.regular, ite_eq_right (by omega), ← sum_walkNum, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    have := le_one h hd he le_rfl x y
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

lemma sum_two_four (x : V) :
    ∑ y, walkNum G (i + 2) x y * walkNum G (i + 4) x y = 2 * ant G (i + 4) x := by
  rw [shift_two h hd he, ant_eq, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  have := top_le h hd he x y
  unfold qA
  rcases (show walkNum G (i + 3) x y = 0 ∨ walkNum G (i + 3) x y = 1 ∨ walkNum G (i + 3) x y = 2
    by omega) with c | c | c <;> simp [c]

lemma sum_two_three (x : V) :
    ∑ y, walkNum G (i + 2) x y * walkNum G (i + 3) x y = 2 * twin G i x := by
  rw [← (types h hd he x).1]
  refine sum_congr rfl fun y _ => ?_
  have t := top_le h hd he x y
  have := le_one h hd he le_rfl x y
  unfold qB
  rcases (show walkNum G (i + 2) x y = 0 ∨ walkNum G (i + 2) x y = 1 by omega) with c | c
  · simp [c]
  · rcases (show walkNum G (i + 3) x y = 0 ∨ walkNum G (i + 3) x y = 1 by omega) with c' | c' <;>
      simp [c, c']

/-- **`∑_y f (k-3) y * b y = 2 s_x`.** -/
theorem row_three (x : V) :
    ∑ y, walkNum G (i + 1) x y * defect G (i + 4) x y = 2 * twin G i x := by
  rw [← sum_two_three h hd he, ← shift_three h hd he]
  refine sum_congr rfl fun y _ => ?_
  rcases Nat.eq_zero_or_pos (walkNum G (i + 1) x y) with c | c
  · rw [c, zero_mul, zero_mul]
  · have D := defect_split h hd he x y
    rw [low_eq_zero h hd he le_rfl (by omega) c,
      eq_zero h hd he (b := i + 2) c (by omega) (by omega),
      eq_zero h hd he (b := i + 3) c (by omega) (by omega)] at D
    have := le_one h hd he (show i + 1 ≤ i + 2 by omega) x y
    rw [show defect G (i + 4) x y = walkNum G (i + 4) x y by omega]

/-- **`∑_y f (k-2) y * b y = 2 r_x + 2 s_x`.** -/
theorem row_two (x : V) : ∑ y, walkNum G (i + 2) x y * defect G (i + 4) x y =
    2 * ant G (i + 4) x + 2 * twin G i x := by
  rw [← sum_two_three h hd he, ← sum_two_four h hd he, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  rcases Nat.eq_zero_or_pos (walkNum G (i + 2) x y) with c | c
  · simp [c]
  · have D := defect_split h hd he x y
    rw [low_eq_zero h hd he (by omega) (by omega) c,
      eq_zero h hd he (b := i + 1) c (by omega) (by omega)] at D
    have := le_one h hd he le_rfl x y
    rw [show defect G (i + 4) x y = walkNum G (i + 4) x y + walkNum G (i + 3) x y by omega, mul_add]

/-- The case of a cycle of length `2k - 3`. -/
lemma row_one_twin (x : V) (hs : twin G i x = 1) :
    ∑ y, walkNum G (i + 3) x y * defect G (i + 4) x y + 2 ≤ e := by
  obtain ⟨t1, t2⟩ := types h hd he x
  have r0 : ant G (i + 4) x = 0 := by omega
  have S := sum_two_four h hd he x
  rw [r0, mul_zero, sum_eq_zero_iff] at S
  have point : ∀ y, walkNum G (i + 1) x y * defect G (i + 4) x y +
      walkNum G (i + 2) x y * defect G (i + 4) x y + walkNum G (i + 3) x y * defect G (i + 4) x y ≤
        defect G (i + 4) x y + qB G i x y := by
    intro y
    have T := top_le h hd he x y
    have q0 : qA G i x y = 0 := by
      rw [ant_eq, sum_eq_zero_iff] at r0
      exact r0 y (mem_univ y)
    have q1 : ¬ 2 ≤ walkNum G (i + 3) x y := fun c => by
      unfold qA at q0; rw [ite_eq_left c] at q0; omega
    rw [← add_mul, ← add_mul]
    by_cases c : 1 ≤ walkNum G (i + 2) x y ∧ 1 ≤ walkNum G (i + 3) x y
    · have q2 : qB G i x y = 1 := ite_eq_left c
      have z := S y (mem_univ y)
      have D := defect_split h hd he x y
      rw [low_eq_zero h hd he (by omega) (by omega) c.1] at D
      have z4 : walkNum G (i + 4) x y = 0 := (mul_eq_zero.mp z).resolve_left (by omega)
      have b1 : defect G (i + 4) x y = 1 := by omega
      rw [b1, q2]; omega
    · have le1 : walkNum G (i + 1) x y + walkNum G (i + 2) x y + walkNum G (i + 3) x y ≤ 1 := by
        rcases Nat.eq_zero_or_pos (walkNum G (i + 1) x y) with a | a
        · have := le_one h hd he le_rfl x y
          omega
        · have a2 := eq_zero h hd he (b := i + 2) a (by omega) (by omega)
          have a3 := eq_zero h hd he (b := i + 3) a (by omega) (by omega)
          have := le_one h hd he (show i + 1 ≤ i + 2 by omega) x y
          omega
      have := Nat.mul_le_mul_right (defect G (i + 4) x y) le1
      omega
  have all := sum_le_sum fun y (_ : y ∈ univ) => point y
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, row_three h hd he, row_two h hd he,
    h.sum_defect, t1, r0, hs] at all
  omega

/-- The case of a cycle of length `2k - 2`; `p` is opposite to `x`, and `s` counts the neighbours
of `p` at distance `k - 1`. -/
lemma row_one_ant (x : V) (hr : ant G (i + 4) x = 1) :
    ∑ y, walkNum G (i + 3) x y * defect G (i + 4) x y + 2 * d ≤ 2 * e := by
  have row := h.sum_defect x
  obtain ⟨p, hp⟩ := card_eq_one.mp hr
  have p2 : 2 ≤ walkNum G (i + 3) x p :=
    (mem_filter.mp (hp ▸ mem_singleton_self p : p ∈ univ.filter _)).2
  have only : ∀ y, y ≠ p → walkNum G (i + 3) x y ≤ 1 := fun y hy => by
    by_contra c
    have : y ∈ univ.filter fun p => 2 ≤ walkNum G (i + 4 - 1) x p :=
      mem_filter.mpr ⟨mem_univ y, not_le.mp c⟩
    rw [hp, mem_singleton] at this
    exact hy this
  have T := top_le h hd he x p
  have pz : walkNum G (i + 2) x p = 0 := by omega
  have pe : walkNum G (i + 3) x p = 2 := by omega
  set s := ∑ z ∈ G.neighborFinset p, walkNum G (i + 3) x z with hs
  have N1 : s = walkNum G (i + 4) x p := by
    have := rec3 h x p
    rwa [pz, mul_zero, add_zero] at this
  have N0 : 2 ≤ ∑ z ∈ G.neighborFinset p, walkNum G (i + 2) x z := by
    rw [rec2 h x p, pe]; omega
  have N2 : 2 * (d - 1) ≤ ∑ z ∈ G.neighborFinset p, walkNum G (i + 4) x z := by
    have := sum_walkNum_succ h.regular (i + 3) x p
    rw [ite_eq_right (by omega), pe] at this
    have e4 : ∑ z ∈ G.neighborFinset p, walkNum G (i + 3 + 1) x z =
      ∑ z ∈ G.neighborFinset p, walkNum G (i + 4) x z := rfl
    omega
  have bp : defect G (i + 4) x p = 1 + s := by
    have D := defect_split h hd he x p
    rw [low_eq_zero h hd he (a := i + 3) (by omega) (by omega) (by omega)] at D
    omega
  have bz := sum_le_sum fun z (_ : z ∈ G.neighborFinset p) =>
    show walkNum G (i + 2) x z + walkNum G (i + 3) x z + walkNum G (i + 4) x z ≤
      defect G (i + 4) x z + 1 by
        have D := defect_split h hd he x z
        omega
  have cd : #(G.neighborFinset p) = d := by
    rw [card_neighborFinset_eq_degree, h.regular.degree_eq]
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_const, cd, smul_eq_mul, mul_one,
    ← hs] at bz
  have total := h.sum_le x (insert p (G.neighborFinset p)) (defect G (i + 4) x) fun _ _ => le_rfl
  rw [sum_insert (by simp), bp] at total
  have point : ∀ y, walkNum G (i + 3) x y * defect G (i + 4) x y +
      (if y ∈ G.neighborFinset p then 1 else 0) ≤ defect G (i + 4) x y +
        (if y ∈ G.neighborFinset p then walkNum G (i + 3) x y else 0) +
          (if y = p then defect G (i + 4) x y else 0) := by
    intro y
    by_cases c1 : y = p
    · subst c1
      rw [ite_eq_right (by simp), ite_eq_right (by simp), ite_eq_left rfl, pe]; omega
    rw [ite_eq_right c1]
    have h2 := only y c1
    by_cases c2 : y ∈ G.neighborFinset p
    · rw [ite_eq_left c2, ite_eq_left c2]
      have h1 : 1 ≤ defect G (i + 4) x y := by
        have := key h hd he x y
        have := single_le_sum (f := qA G i x) (fun _ _ => Nat.zero_le _)
          ((mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp c2).symm :
            p ∈ G.neighborFinset y)
        have q : qA G i x p = 1 := ite_eq_left p2
        omega
      rcases (show walkNum G (i + 3) x y = 0 ∨ walkNum G (i + 3) x y = 1 by omega) with c | c <;>
        rw [c] <;> omega
    · rw [ite_eq_right c2, ite_eq_right c2]
      rcases (show walkNum G (i + 3) x y = 0 ∨ walkNum G (i + 3) x y = 1 by omega) with c | c <;>
        rw [c] <;> omega
  have all := sum_le_sum fun y (_ : y ∈ univ) => point y
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, row, sum_ite_eq' univ p,
    ite_eq_left (mem_univ p), bp, sum_ite_mem, sum_ite_mem, univ_inter, ← hs, sum_const, cd,
    smul_eq_mul, mul_one] at all
  omega

/-- **`∑_y f (k-1) y * b y ≤ e - (2d - e) r_x - 2 s_x`.** -/
theorem row_one (x : V) : ∑ y, walkNum G (i + 3) x y * defect G (i + 4) x y +
    2 * d * ant G (i + 4) x + 2 * twin G i x ≤ e + e * ant G (i + 4) x := by
  obtain ⟨t1, t2⟩ := types h hd he x
  rcases (show (ant G (i + 4) x = 0 ∧ twin G i x = 0) ∨ (ant G (i + 4) x = 0 ∧ twin G i x = 1) ∨
    (ant G (i + 4) x = 1 ∧ twin G i x = 0) by omega) with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · rw [a, b, mul_zero, mul_zero, mul_zero, add_zero, add_zero, add_zero, ← h.sum_defect x]
    refine sum_le_sum fun y _ => ?_
    rw [ant_eq, sum_eq_zero_iff] at a
    have q0 := a y (mem_univ y)
    unfold qA at q0
    have : walkNum G (i + 3) x y ≤ 1 := by
      by_contra c
      rw [ite_eq_left (by omega)] at q0
      omega
    exact (Nat.mul_le_mul_right _ this).trans (by omega)
  · have := row_one_twin h hd he x b
    rw [a, b]; omega
  · have := row_one_ant h hd he x a
    rw [a, b]; omega

/-- `F 0 + … + F (k-1) ≤ 1 + qA + qB`. -/
lemma low_le (x y : V) :
    ∑ j ∈ range (i + 4), walkNum G j x y ≤ 1 + qA G i x y + qB G i x y := by
  have M := mult_le_two h hd (by omega) he x y
  rw [mult_eq_sum_walkNum, show i + 4 - 1 + 1 = i + 4 by omega] at M
  by_contra c
  have two : ∑ j ∈ range (i + 4), walkNum G j x y = 2 := by omega
  have qa : ¬ 2 ≤ walkNum G (i + 3) x y := fun a => by
    have : qA G i x y = 1 := ite_eq_left a
    omega
  have qb : ¬ (1 ≤ walkNum G (i + 2) x y ∧ 1 ≤ walkNum G (i + 3) x y) := fun a => by
    have : qB G i x y = 1 := ite_eq_left a
    omega
  obtain ⟨j, hj, hj0⟩ := exists_ne_zero_of_sum_ne_zero
    (show ∑ j ∈ range (i + 4), walkNum G j x y ≠ 0 by omega)
  have hj' := mem_range.mp hj
  have pj := Nat.one_le_iff_ne_zero.mpr hj0
  have rest : ∑ a ∈ range (i + 4), walkNum G a x y = walkNum G j x y :=
    sum_eq_single_of_mem j hj fun a ha haj => by
      rw [mem_range] at ha
      by_contra c1
      have pa := Nat.one_le_iff_ne_zero.mpr c1
      have := add_ge h hd he pj pa (Ne.symm haj)
      rcases (show (j = i + 2 ∧ a = i + 3) ∨ (j = i + 3 ∧ a = i + 2) by omega) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact qb ⟨pj, pa⟩
      · exact qb ⟨pa, pj⟩
  rcases (show j ≤ i + 2 ∨ j = i + 3 by omega) with c1 | rfl
  · have := le_one h hd he c1 x y
    omega
  · omega

end Three

end LeapsInBounds.Proofs.RegularWindow
