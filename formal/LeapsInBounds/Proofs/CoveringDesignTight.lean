module

public import LeapsInBounds.Proofs.CoveringDesignLift
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Pair coverings with v = r(k − 1) + 1 and k > r

Call a point tight if it occurs in exactly r blocks. The blocks through it
partition the other points once it is removed. If there are more than k
tight points, every block A misses some tight point x. Each block through
x that meets A in a tight point meets A only there. At least one of the r
blocks through x must meet A twice, since k > r. Hence A contains at most
r − 1 tight points. Counting from any tight point now bounds their total.

The last four applications reuse the point-deletion theorem from PR #621.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.CoveringDesignTight

open Finset LeapsInBounds.CoveringDesign CoveringDesignLift

variable {v k r : ℕ} {B : Finset (Finset (Fin v))}

private def star (B : Finset (Finset (Fin v))) (x : Fin v) := B.filter (x ∈ ·)

private def tight (B : Finset (Finset (Fin v))) (r : ℕ) :=
  univ.filter fun x => (star B x).card = r

private theorem count (A : Finset (Fin v)) (P : Finset (Finset (Fin v))) :
    ∑ x ∈ A, (star P x).card = ∑ b ∈ P, (A ∩ b).card := by
  simp only [star, card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => by rw [← card_filter, filter_mem_eq_inter]

private theorem meets (hB : IsCovering v k 2 B) {x y : Fin v} (hne : y ≠ x) :
    1 ≤ (star (star B x) y).card := by
  obtain ⟨b,hb,sub⟩ := hB.2 {y,x} (card_pair_eq_two_iff.mpr hne)
  exact card_pos.mpr ⟨b, mem_filter.mpr ⟨mem_filter.mpr ⟨hb, sub (by simp)⟩, sub (by simp)⟩⟩

/-- Count the points of A using the blocks through x. -/
private theorem cover (hB : IsCovering v k 2 B) {x : Fin v} {A : Finset (Fin v)}
    (hx : x ∉ A) : A.card ≤ ∑ b ∈ star B x, (A ∩ b).card := by
  rw [← count]
  have h := sum_le_sum (s := A) (fun y hy => meets hB (show y ≠ x from
    fun he => hx (he ▸ hy)))
  simpa using h

private theorem others (hB : IsCovering v k 2 B) (x : Fin v) :
    ∑ y ∈ univ.erase x, (star (star B x) y).card = (star B x).card * (k - 1) := by
  rw [count]
  apply sum_const_nat
  intro b hb
  obtain ⟨h, hx⟩ := mem_filter.mp hb
  rw [show univ.erase x ∩ b = b.erase x by ext; simp,
    card_erase_of_mem hx, hB.1 b h]

private theorem minimum_degree (hB : IsCovering v k 2 B) (hk : 1 < k)
    (hv : v = r * (k - 1) + 1) (x : Fin v) : r ≤ (star B x).card := by
  have h := sum_le_sum (s := univ.erase x)
    (fun y hy => meets hB (mem_erase.mp hy).1)
  rw [others hB, sum_const, smul_eq_mul, mul_one, card_erase_of_mem (mem_univ x),
    card_univ, Fintype.card_fin, show v - 1 = r * (k - 1) by omega] at h
  exact Nat.le_of_mul_le_mul_right h (by omega)

/-- Two different blocks containing a tight point have no other common point. -/
private theorem unique (hB : IsCovering v k 2 B) (hv : v = r * (k - 1) + 1)
    {x : Fin v} (hx : x ∈ tight B r) {a b : Finset (Fin v)}
    (ha : a ∈ B) (hb : b ∈ B) (hne : a ≠ b) (hxa : x ∈ a) (hxb : x ∈ b)
    {y : Fin v} (hya : y ∈ a) (hyb : y ∈ b) : y = x := by
  by_contra h
  have low := fun z (hz : z ∈ univ.erase x) => meets hB (mem_erase.mp hz).1
  have eq : ∑ _z ∈ univ.erase x, 1 = ∑ z ∈ univ.erase x, (star (star B x) z).card := by
    rw [others hB, (mem_filter.mp hx).2, sum_const, smul_eq_mul, mul_one,
      card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin, hv, Nat.add_sub_cancel]
  have e := (sum_eq_sum_iff_of_le low).mp eq y (mem_erase.mpr ⟨h, mem_univ _⟩)
  exact hne (card_le_one_iff.mp e.ge (mem_filter.mpr ⟨mem_filter.mpr ⟨ha,hxa⟩,hya⟩)
    (mem_filter.mpr ⟨mem_filter.mpr ⟨hb,hxb⟩,hyb⟩))

/-- At least one of the r blocks through a tight point off a must cover
two points of a. That block cannot meet a in any tight point. -/
private theorem block_cap (hB : IsCovering v k 2 B) (hv : v = r * (k - 1) + 1)
    (hrk : r < k) (many : k < (tight B r).card) (a : Finset (Fin v)) (ha : a ∈ B) :
    (tight B r ∩ a).card < r := by
  obtain ⟨x, hx, hxa⟩ := exists_mem_notMem_of_card_lt_card ((hB.1 a ha).trans_lt many)
  have dx : (star B x).card = r := (mem_filter.mp hx).2
  have big : ∃ b ∈ star B x, 1 < (a ∩ b).card := by
    by_contra! small
    have h := (cover hB hxa).trans (sum_le_sum small)
    rw [sum_const, smul_eq_mul, mul_one, dx, hB.1 a ha] at h
    exact hrk.not_ge h
  have exclusive (b) (hb : b ∈ star B x) (z) (hz : z ∈ (tight B r ∩ a) ∩ b)
      (y) (hy : y ∈ a ∩ b) : y = z := by
    obtain ⟨hz', hzb⟩ := mem_inter.mp hz
    obtain ⟨hzt, hza⟩ := mem_inter.mp hz'
    obtain ⟨hbB, hxb⟩ := mem_filter.mp hb
    exact unique hB hv hzt ha hbB (fun e => hxa (e.symm ▸ hxb)) hza hzb
      (mem_inter.mp hy).1 (mem_inter.mp hy).2
  have cap (b) (hb : b ∈ star B x) : ((tight B r ∩ a) ∩ b).card ≤ 1 := by
    apply card_le_one_iff.mpr
    intro y z hy hz
    exact exclusive b hb z hz y (mem_inter.mpr
      ⟨(mem_inter.mp (mem_inter.mp hy).1).2, (mem_inter.mp hy).2⟩)
  have strict : ∃ b ∈ star B x, ((tight B r ∩ a) ∩ b).card < 1 := by
    obtain ⟨b, hb, two⟩ := big
    refine ⟨b, hb, ?_⟩
    by_contra! nonempty
    obtain ⟨z,hz⟩ := card_pos.mp nonempty
    exact two.not_ge (card_le_one_iff.mpr fun hy hw =>
      (exclusive b hb z hz _ hy).trans (exclusive b hb z hz _ hw).symm)
  have h := (cover hB (A := tight B r ∩ a) (x := x)
    (fun hx' => hxa (mem_inter.mp hx').2)).trans_lt (sum_lt_sum cap strict)
  simpa [dx] using h

private theorem tight_cap (hB : IsCovering v k 2 B) (hv : v = r * (k - 1) + 1)
    (hrk : r < k) : (tight B r).card ≤ max k (1 + r * (r - 2)) := by
  by_cases small : (tight B r).card ≤ k
  · exact le_max_of_le_left small
  have many := Nat.lt_of_not_ge small
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.zero_le k |>.trans_lt many)
  have dx : (star B x).card = r := (mem_filter.mp hx).2
  have bound (b) (hb : b ∈ star B x) : ((tight B r).erase x ∩ b).card ≤ r - 2 := by
    obtain ⟨hbB,hxb⟩ := mem_filter.mp hb
    have h := block_cap hB hv hrk many b hbB
    rw [show (tight B r).erase x ∩ b = (tight B r ∩ b).erase x by
      ext; simp, card_erase_of_mem (mem_inter.mpr ⟨hx,hxb⟩)]
    omega
  have h := (cover hB (notMem_erase x (tight B r))).trans (sum_le_sum bound)
  rw [card_erase_of_mem hx, sum_const, smul_eq_mul, dx] at h
  exact le_max_of_le_right (by omega)

/-- Every non-tight point contributes at least r + 1 incidences. -/
theorem incidence_bound (hB : IsCovering v k 2 B) (hv : v = r * (k - 1) + 1)
    (hr : 2 ≤ r) (hrk : r < k) :
    v * (r + 1) ≤ B.card * k + max k (1 + r * (r - 2)) := by
  have pt (x : Fin v) (_ : x ∈ (univ : Finset (Fin v))) :
      r + 1 ≤ (star B x).card + (if x ∈ tight B r then 1 else 0) := by
    have h := minimum_degree hB (by omega) hv x
    simp only [tight, mem_filter, mem_univ, true_and]
    split <;> omega
  have total : ∑ b ∈ B, ((univ : Finset (Fin v)) ∩ b).card = B.card * k :=
    sum_const_nat fun b hb => by rw [univ_inter, hB.1 b hb]
  have h := sum_le_sum pt
  rw [sum_const, smul_eq_mul, card_univ, Fintype.card_fin, sum_add_distrib,
    count, total, ← card_filter, filter_mem_eq_inter, univ_inter] at h
  exact h.trans (Nat.add_le_add_left (tight_cap hB hv hrk) _)

/-- A numerical test for a lower bound on any pair covering with tight parameters. -/
theorem lowerBound_of_tight {m : ℕ} (r : ℕ) (hr : 2 ≤ r) (hrk : r < k)
    (hv : v = r * (k - 1) + 1)
    (test : (m - 1) * k + max k (1 + r * (r - 2)) < v * (r + 1)) :
    LowerBound v k 2 m := by
  intro B hB
  by_contra! h
  have le := Nat.mul_le_mul_right k (show B.card ≤ m - 1 by omega)
  exact test.not_ge ((incidence_bound hB hv hr hrk).trans (Nat.add_le_add_right le _))

theorem lower_10_4_2 : LowerBound 10 4 2 9 :=
  lowerBound_of_tight 3 (by decide) (by decide) rfl (by decide)

theorem lower_13_5_2 : LowerBound 13 5 2 10 :=
  lowerBound_of_tight 3 (by decide) (by decide) rfl (by decide)

theorem lower_16_6_2 : LowerBound 16 6 2 10 :=
  lowerBound_of_tight 3 (by decide) (by decide) rfl (by decide)

theorem lower_11_5_3 : LowerBound 11 5 3 20 :=
  pointDeletion lower_10_4_2

theorem lower_14_6_3 : LowerBound 14 6 3 24 :=
  pointDeletion lower_13_5_2

theorem lower_15_7_4 : LowerBound 15 7 4 52 :=
  pointDeletion lower_14_6_3

theorem lower_16_8_5 : LowerBound 16 8 5 104 :=
  pointDeletion lower_15_7_4

end LeapsInBounds.Proofs.CoveringDesignTight
