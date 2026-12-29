import LeapsInBounds.Proofs.RamseyCounting
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counting over a base and two further points

A coloring of the pairs of a set `S` is studied through the injective tuples of `b + 2` points of
`S`: a base of `b` points and two further points `u ≠ w`. A function of the colors on the tuple
whose sum over `u, w` is nonnegative for every base has a nonnegative sum over all tuples, also
after the points are permuted. If it is negative, summed over the permutations, on every coloring
of `b + 2` points without a forbidden clique, then `S` has a forbidden clique (`absurd_of_points`).
Nonnegative sums come from squares and from products of slacks of the numbers of points that see
part of the base in given colors (`sq_nonneg'`, `slack_mul`, `slack_slack`, `card_common`).
-/

namespace LeapsInBounds.Proofs.RamseyPoints

open Finset LeapsInBounds.Proofs.RamseyCounting

variable {V : Type} [DecidableEq V] {r N b : ℕ} {col : V → V → Fin r} {S : Finset V}

/-- The injective `N`-tuples of points of `S`. -/
def tuples (S : Finset V) (N : ℕ) : Finset (Fin N → V) :=
  (Fintype.piFinset fun _ => S).filter Function.Injective

lemma mem_tuples {q : Fin N → V} : q ∈ tuples S N ↔ (∀ i, q i ∈ S) ∧ Function.Injective q := by
  simp [tuples, Fintype.mem_piFinset]

/-- The points of `S` that are not in the tuple. -/
def rest (S : Finset V) (z : Fin N → V) : Finset V := S \ univ.image z

lemma mem_rest {z : Fin N → V} {u : V} : u ∈ rest S z ↔ u ∈ S ∧ ∀ i, z i ≠ u := by
  simp [rest]

lemma card_rest {z : Fin N → V} (hz : z ∈ tuples S N) : #(rest S z) = #S - N := by
  obtain ⟨h1, h2⟩ := mem_tuples.1 hz
  have hs : univ.image z ⊆ S := fun x hx => by
    obtain ⟨i, _, rfl⟩ := mem_image.1 hx
    exact h1 i
  rw [rest, card_sdiff_of_subset hs, card_image_of_injective _ h2, card_univ, Fintype.card_fin]

lemma snoc_mem {z : Fin N → V} {u : V} :
    (Fin.snoc z u : Fin (N + 1) → V) ∈ tuples S (N + 1) ↔ z ∈ tuples S N ∧ u ∈ rest S z := by
  rw [mem_tuples, mem_tuples, mem_rest]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨fun i => ?_, fun i j e => ?_⟩, ?_, fun i e => ?_⟩
    · simpa using h1 i.castSucc
    · exact Fin.castSucc_injective _ (h2 (by simpa using e))
    · simpa using h1 (Fin.last N)
    · have := h2 (a₁ := i.castSucc) (a₂ := Fin.last N) (by simpa using e)
      exact absurd this (Fin.castSucc_lt_last i).ne
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨fun i => ?_, fun i j e => ?_⟩
    · induction i using Fin.lastCases with
      | last => simpa using h3
      | cast i => simpa using h1 i
    · induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => rfl
        | cast j => exact absurd (by simpa using e.symm) (h4 j)
      | cast i =>
        induction j using Fin.lastCases with
        | last => exact absurd (by simpa using e) (h4 i)
        | cast j => exact congrArg _ (h2 (by simpa using e))

lemma sum_tuples_succ (f : (Fin N → V) → V → ℤ) :
    ∑ q ∈ tuples S (N + 1), f (Fin.init q) (q (Fin.last N)) =
      ∑ z ∈ tuples S N, ∑ u ∈ rest S z, f z u := by
  rw [sum_sigma']
  refine sum_nbij' (fun q => ⟨Fin.init q, q (Fin.last N)⟩) (fun p => Fin.snoc p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro q hq
    rw [mem_sigma]
    exact snoc_mem.1 (by rwa [Fin.snoc_init_self])
  · intro p hp
    exact snoc_mem.2 (mem_sigma.1 hp)
  · intro q _
    exact Fin.snoc_init_self q
  · intro p _
    simp
  · intro q _
    rfl

lemma rest_snoc (z : Fin N → V) (u : V) :
    rest S (Fin.snoc z u : Fin (N + 1) → V) = (rest S z).erase u := by
  ext w
  rw [mem_erase, mem_rest, mem_rest]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun e => h2 (Fin.last N) (by simpa using e.symm), h1, fun i => by
      simpa using h2 i.castSucc⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h2, fun i => ?_⟩
    induction i using Fin.lastCases with
    | last => simpa using fun e => h1 e.symm
    | cast i => simpa using h3 i

/-- Base, first and second further point of a tuple. -/
lemma sum_tuples_two (f : (Fin b → V) → V → V → ℤ) :
    ∑ q ∈ tuples S (b + 2), f (Fin.init (Fin.init q)) (q (Fin.last b).castSucc) (q (Fin.last (b + 1))) =
      ∑ z ∈ tuples S b, ∑ u ∈ rest S z, ∑ w ∈ (rest S z).erase u, f z u w := by
  have h1 := sum_tuples_succ (S := S) (N := b + 1)
    (fun q w => f (Fin.init q) (q (Fin.last b)) w)
  refine Eq.trans h1 ?_
  rw [← sum_tuples_succ (S := S) (N := b) (fun z u => ∑ w ∈ (rest S z).erase u, f z u w)]
  refine sum_congr rfl fun q _ => ?_
  rw [← rest_snoc, Fin.snoc_init_self]

/-! ### Patterns -/

/-- The colors on a tuple. -/
def pat (col : V → V → Fin r) (q : Fin N → V) (i j : Fin N) : Fin r := col (q i) (q j)

/-- A coloring of `N` points without a forbidden clique. -/
def Allowed (k : Fin r → ℕ) (x : Fin N → Fin N → Fin r) : Prop :=
  ∀ c, ∀ T : Finset (Fin N), #T = k c → ¬ ∀ i ∈ T, ∀ j ∈ T, i ≠ j → x i j = c

lemma allowed_pat {k : Fin r → ℕ} (free : Free col S k) {q : Fin N → V} (hq : q ∈ tuples S N) :
    Allowed k (pat col q) := by
  obtain ⟨h1, h2⟩ := mem_tuples.1 hq
  intro c T hT hm
  refine free c (T.image q) (fun x hx => ?_) ((card_image_of_injective _ h2).trans hT) ?_
  · obtain ⟨i, _, rfl⟩ := mem_image.1 hx
    exact h1 i
  · intro x hx y hy hxy
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hy
    exact hm i hi j hj fun e => hxy (congrArg q e)

lemma sum_reorder (σ : Equiv.Perm (Fin N)) (f : (Fin N → V) → ℤ) :
    ∑ q ∈ tuples S N, f (q ∘ σ) = ∑ q ∈ tuples S N, f q := by
  refine sum_nbij' (fun q => q ∘ σ) (fun q => q ∘ σ.symm) ?_ ?_ ?_ ?_ ?_
  · intro q hq
    obtain ⟨h1, h2⟩ := mem_tuples.1 hq
    exact mem_tuples.2 ⟨fun i => h1 _, h2.comp σ.injective⟩
  · intro q hq
    obtain ⟨h1, h2⟩ := mem_tuples.1 hq
    exact mem_tuples.2 ⟨fun i => h1 _, h2.comp σ.symm.injective⟩
  · intro q _
    funext i
    simp
  · intro q _
    funext i
    simp
  · intro q _
    rfl

lemma tuples_nonempty (h : N ≤ #S) : (tuples S N).Nonempty := by
  obtain ⟨T, hT, hc⟩ := exists_subset_card_eq h
  let e := (T.equivFinOfCardEq hc).symm
  exact ⟨fun i => (e i : V), mem_tuples.2 ⟨fun i => hT (e i).2, fun i j h =>
    e.injective (Subtype.ext h)⟩⟩

lemma sum_reorder' {q' : Fin N → Fin N} (h : q' ∈ tuples univ N) (f : (Fin N → V) → ℤ) :
    ∑ q ∈ tuples S N, f (q ∘ q') = ∑ q ∈ tuples S N, f q :=
  sum_reorder (Equiv.ofBijective q' (Finite.injective_iff_bijective.1 (mem_tuples.1 h).2)) f

/-- Reordering the points before does not change a sum over all orders. -/
lemma sum_precomp {τ : Fin N → Fin N} (h : τ ∈ tuples univ N) (f : (Fin N → Fin N) → ℤ) :
    ∑ q ∈ tuples univ N, f (τ ∘ q) = ∑ q ∈ tuples univ N, f q := by
  let e := Equiv.ofBijective τ (Finite.injective_iff_bijective.1 (mem_tuples.1 h).2)
  refine sum_nbij' (fun q => e ∘ q) (fun q => e.symm ∘ q) ?_ ?_ ?_ ?_ ?_
  · intro q hq
    exact mem_tuples.2 ⟨fun i => mem_univ _, e.injective.comp (mem_tuples.1 hq).2⟩
  · intro q hq
    exact mem_tuples.2 ⟨fun i => mem_univ _, e.symm.injective.comp (mem_tuples.1 hq).2⟩
  · intro q _
    funext i
    simp
  · intro q _
    funext i
    simp
  · intro q _
    rfl

/-- The main counting argument. -/
theorem absurd_of_points {k : Fin r → ℕ} (sym : ∀ x y, col x y = col y x) (free : Free col S k)
    (hN : N ≤ #S) (g : (Fin N → Fin N → Fin r) → ℤ)
    (hpos : 0 ≤ ∑ q ∈ tuples S N, g (pat col q))
    (hneg : ∀ x : Fin N → Fin N → Fin r, (∀ i j, x i j = x j i) → Allowed k x →
      ∑ q ∈ tuples (univ : Finset (Fin N)) N, g (pat x q) < 0) : False := by
  have h1 : ∑ q ∈ tuples S N, ∑ q' ∈ tuples (univ : Finset (Fin N)) N, g (pat col (q ∘ q')) =
      ∑ _q' ∈ tuples (univ : Finset (Fin N)) N, ∑ q ∈ tuples S N, g (pat col q) := by
    rw [sum_comm]
    exact sum_congr rfl fun q' h => sum_reorder' h fun q => g (pat col q)
  have h2 : ∑ q ∈ tuples S N, ∑ q' ∈ tuples (univ : Finset (Fin N)) N, g (pat col (q ∘ q')) < 0 :=
    sum_neg (fun q hq => hneg (pat col q) (fun i j => sym _ _) (allowed_pat free hq))
      (tuples_nonempty hN)
  rw [h1] at h2
  exact absurd (sum_nonneg fun _ _ => hpos) (not_le.2 h2)

/-! ### Sums over the ordered pairs of a set -/

section Pairs
variable (X : Finset V)

lemma pair_mul (f g : V → ℤ) :
    ∑ u ∈ X, ∑ w ∈ X.erase u, f u * g w = (∑ u ∈ X, f u) * (∑ u ∈ X, g u) - ∑ u ∈ X, f u * g u := by
  rw [sum_mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun u hu => ?_
  rw [← add_sum_erase X _ hu]
  ring

lemma pair_left (f : V → ℤ) :
    ∑ u ∈ X, ∑ _w ∈ X.erase u, f u = ((#X : ℤ) - 1) * ∑ u ∈ X, f u := by
  have h := pair_mul X f fun _ => 1
  simp only [mul_one, sum_const, nsmul_eq_mul] at h
  simp only [sum_const, nsmul_eq_mul]
  rw [h]
  ring

lemma pair_right (g : V → ℤ) :
    ∑ u ∈ X, ∑ w ∈ X.erase u, g w = ((#X : ℤ) - 1) * ∑ u ∈ X, g u := by
  have h := pair_mul X (fun _ => 1) g
  simp only [one_mul, sum_const, nsmul_eq_mul, mul_one] at h
  rw [h]
  ring

lemma pair_const (c : ℤ) : ∑ u ∈ X, ∑ _w ∈ X.erase u, c = ((#X : ℤ) - 1) * (#X * c) := by
  rw [pair_left X fun _ => c, sum_const, nsmul_eq_mul]

lemma sq_nonneg' (hX : 1 ≤ #X) (y : V → ℤ) :
    0 ≤ ∑ u ∈ X, ∑ w ∈ X.erase u,
      (2 * ((#X : ℤ) - 1) * (y u * y w) + (y u * y u + y w * y w)) := by
  have h := pair_mul X y y
  have h1 := pair_left X fun u => y u * y u
  have h2 := pair_right X fun u => y u * y u
  have hx : (0 : ℤ) ≤ #X - 1 := by
    have : (1 : ℤ) ≤ #X := by exact_mod_cast hX
    linarith
  simp only [sum_add_distrib, ← mul_sum _ _ (2 * ((#X : ℤ) - 1))]
  rw [h, h1, h2]
  nlinarith [mul_nonneg hx (mul_self_nonneg (∑ u ∈ X, y u))]

/-- `(a - ∑ f) (∑ g) ≥ 0`. -/
lemma slack_mul (hX : 1 ≤ #X) (f g : V → ℤ) (a : ℤ) (hf : ∑ u ∈ X, f u ≤ a) (hg : ∀ u ∈ X, 0 ≤ g u) :
    0 ≤ ∑ u ∈ X, ∑ w ∈ X.erase u, (a * (g u + g w) -
      (((#X : ℤ) - 1) * (f u * g w + g u * f w) + (f u * g u + f w * g w))) := by
  have h1 := pair_mul X f g
  have h2 := pair_mul X g f
  have h3 := pair_left X fun u => f u * g u
  have h4 := pair_right X fun u => f u * g u
  have h5 := pair_left X g
  have h6 := pair_right X g
  have h7 : ∑ u ∈ X, g u * f u = ∑ u ∈ X, f u * g u := sum_congr rfl fun _ _ => mul_comm _ _
  have hx : (0 : ℤ) ≤ #X - 1 := by
    have : (1 : ℤ) ≤ #X := by exact_mod_cast hX
    linarith
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum _ _ a, ← mul_sum _ _ ((#X : ℤ) - 1)]
  rw [h1, h2, h3, h4, h5, h6, h7]
  nlinarith [mul_nonneg hx (mul_nonneg (sub_nonneg.2 hf) (sum_nonneg hg))]

/-- `(a - ∑ f) (c - ∑ g) ≥ 0`. -/
lemma slack_slack (hX : 1 ≤ #X) (f g : V → ℤ) (a c : ℤ) (hf : ∑ u ∈ X, f u ≤ a)
    (hg : ∑ u ∈ X, g u ≤ c) :
    0 ≤ ∑ u ∈ X, ∑ w ∈ X.erase u, ((2 * (a * c) + (#X : ℤ) * (((#X : ℤ) - 1) *
      (f u * g w + g u * f w) + (f u * g u + f w * g w))) -
        (#X : ℤ) * (a * (g u + g w) + c * (f u + f w))) := by
  have h1 := pair_mul X f g
  have h2 := pair_mul X g f
  have h3 := pair_left X fun u => f u * g u
  have h4 := pair_right X fun u => f u * g u
  have h5 := pair_left X g
  have h6 := pair_right X g
  have h8 := pair_left X f
  have h9 := pair_right X f
  have h0 := pair_const X (2 * (a * c))
  have h7 : ∑ u ∈ X, g u * f u = ∑ u ∈ X, f u * g u := sum_congr rfl fun _ _ => mul_comm _ _
  have hx : (0 : ℤ) ≤ #X - 1 := by
    have : (1 : ℤ) ≤ #X := by exact_mod_cast hX
    linarith
  have hx' : (0 : ℤ) ≤ #X := by linarith
  rw [show (∑ u ∈ X, ∑ w ∈ X.erase u, ((2 * (a * c) + (#X : ℤ) * (((#X : ℤ) - 1) *
      (f u * g w + g u * f w) + (f u * g u + f w * g w))) -
        (#X : ℤ) * (a * (g u + g w) + c * (f u + f w)))) =
      (∑ u ∈ X, ∑ _w ∈ X.erase u, 2 * (a * c)) + (#X : ℤ) * (((#X : ℤ) - 1) *
        ((∑ u ∈ X, ∑ w ∈ X.erase u, f u * g w) + ∑ u ∈ X, ∑ w ∈ X.erase u, g u * f w) +
        ((∑ u ∈ X, ∑ _w ∈ X.erase u, f u * g u) + ∑ u ∈ X, ∑ w ∈ X.erase u, f w * g w)) -
        (#X : ℤ) * (a * ((∑ u ∈ X, ∑ _w ∈ X.erase u, g u) + ∑ u ∈ X, ∑ w ∈ X.erase u, g w) +
          c * ((∑ u ∈ X, ∑ _w ∈ X.erase u, f u) + ∑ u ∈ X, ∑ w ∈ X.erase u, f w)) by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]]
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  nlinarith [mul_nonneg (mul_nonneg hx' hx) (mul_nonneg (sub_nonneg.2 hf) (sub_nonneg.2 hg))]

end Pairs

/-! ### Points that see part of the base in given colors -/

/-- `u` sees `z i` in color `t i`, wherever `t i` is a color. -/
def Sees (col : V → V → Fin r) (z : Fin b → V) (t : Fin b → Option (Fin r)) (u : V) : Prop :=
  ∀ i, ∀ c, t i = some c → col (z i) u = c

/-- The number of base points with prescribed color `c`. -/
def cnt (t : Fin b → Option (Fin r)) (c : Fin r) : ℕ := #{i | t i = some c}

theorem card_common {k : Fin r → ℕ} (sym : ∀ x y, col x y = col y x) (free : Free col S k)
    {z : Fin b → V} (hz : z ∈ tuples S b) (t : Fin b → Option (Fin r)) {n : ℕ}
    (mono : ∀ i j, i ≠ j → ∀ c, t i = some c → t j = some c → col (z i) (z j) = c)
    (hk : ∀ c, cnt t c ≤ k c) (h : Bound (fun c => k c - cnt t c) n)
    (U : Finset V) (hU : U ⊆ S) (hs : ∀ u ∈ U, Sees col z t u ∧ ∀ i, t i ≠ none → z i ≠ u) :
    #U < n := by
  obtain ⟨h1, h2⟩ := mem_tuples.1 hz
  by_contra! hn
  obtain ⟨c, T, hT, hcard, hmono⟩ := h V col sym U hn
  let A : Finset V := (univ.filter fun i => t i = some c).image z
  have hA : #A = cnt t c := card_image_of_injective _ h2
  have hdis : Disjoint T A := by
    rw [disjoint_left]
    intro x hx hx'
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hx'
    have hi' : t i = some c := (mem_filter.1 hi).2
    exact (hs _ (hT hx)).2 i (by rw [hi']; exact Option.some_ne_none c) rfl
  refine free c (T ∪ A) (union_subset (hT.trans hU) fun x hx => ?_) ?_ ?_
  · obtain ⟨i, _, rfl⟩ := mem_image.1 hx
    exact h1 i
  · rw [card_union_of_disjoint hdis, hcard, hA]
    exact Nat.sub_add_cancel (hk c)
  · have cross : ∀ x ∈ T, ∀ i, t i = some c → col (z i) x = c := fun x hx i hi =>
      (hs x (hT hx)).1 i c hi
    intro x hx y hy hxy
    rcases mem_union.1 hx with hx | hx <;> rcases mem_union.1 hy with hy | hy
    · exact hmono x hx y hy hxy
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 hy
      rw [sym]
      exact cross x hx i (mem_filter.1 hi).2
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
      exact cross y hy i (mem_filter.1 hi).2
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hy
      exact mono i j (fun e => hxy (congrArg z e)) c (mem_filter.1 hi).2 (mem_filter.1 hj).2

end LeapsInBounds.Proofs.RamseyPoints
