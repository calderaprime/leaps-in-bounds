module

public import LeapsInBounds.Proofs.CoveringDesignCounts

/-!
# Little excess in a triple covering

Write r,p for the point and pair minima. If r(k−1) = (v−1)p,
a pair above p has two endpoints above r. With only one or two
extra incidences, this would force too many blocks on one pair.
-/
@[expose] public section
namespace LeapsInBounds.Proofs.CoveringDesignLinks
open Finset LeapsInBounds.CoveringDesign CoveringDesignCounts CoveringDesignLift
variable {v k t : ℕ} {B : Finset (Finset (Fin v))}

theorem pair_sum (hB : IsCovering v k t B) {x y : Fin v} (ne : y ≠ x) :
    ∑ z ∈ (univ.erase x).erase y, deg (rows (rows B x) y) z =
      mult B x y * (k-2) := by
  rw [sum_deg]
  apply sum_const_nat
  intro a ha
  obtain ⟨ha', hy⟩ := mem_rows.mp ha
  obtain ⟨h,hx⟩ := mem_rows.mp ha'
  rw [show (univ.erase x).erase y ∩ a = (a.erase x).erase y by ext; simp,
      card_erase_of_mem (mem_erase.mpr ⟨ne, hy⟩), card_erase_of_mem hx, hB.1 a h]
  omega

theorem triple (hB : IsCovering v k 3 B) {x y z : Fin v} (h : y ≠ x)
    (hz : z ∈ (univ.erase x).erase y) : 1 ≤ deg (rows (rows B x) y) z := by
  have nz := (mem_erase.mp hz).1
  have nx := (mem_erase.mp (mem_erase.mp hz).2).1
  obtain ⟨a,ha,s⟩ := hB.2 (insert z {y,x}) (by
    rw [card_insert_of_notMem (by simp [nz,nx]),card_pair_eq_two_iff.mpr h])
  exact card_pos.mpr ⟨a, mem_rows.mpr ⟨mem_rows.mpr ⟨mem_rows.mpr
    ⟨ha,s (by simp)⟩,s (by simp)⟩,s (by simp)⟩⟩

/-- Count ordered pairs off x,y in the blocks through x. Each occurrence
of y uses up two sets of k−2 possible ordered pairs. -/
theorem leave_pair (hB : IsCovering v k 3 B) {x y : Fin v} (h : y ≠ x) :
    (v-2)*(v-3) + mult B x y * (k-2) ≤
      (deg B x * (k-1) - mult B x y) * (k-2) := by
  have row (z) (hz : z ∈ (univ.erase x).erase y) :
      (v-3) + deg (rows (rows B x) y) z ≤ mult B x z * (k-2) := by
    obtain ⟨ne,hz'⟩ := mem_erase.mp hz
    have hx := (mem_erase.mp hz').1
    have hh := point_upper (S := (univ.erase x).erase z)
      (f := deg (rows (rows B x) z)) (fun _ hw => triple hB hx hw)
      (mem_erase.mpr ⟨ne.symm,mem_erase.mpr ⟨h,mem_univ _⟩⟩)
    rw [pair_sum hB hx, card_erase_of_mem hz',card_erase_of_mem (mem_univ _),
        card_univ,Fintype.card_fin,mul_one] at hh
    change mult (rows B x) z y + _ ≤ _ at hh
    rw [symm (rows B x) z y] at hh
    change (v-3) + mult (rows B x) y z ≤ _
    omega
  have hh := sum_le_sum row
  have tot := sum_erase_add (univ.erase x) (mult B x) (mem_erase.mpr ⟨h,mem_univ _⟩)
  rw [others hB] at tot
  rw [sum_add_distrib, sum_const, Nat.nsmul_eq_mul, pair_sum hB h, ← sum_mul,
    card_erase_of_mem (mem_erase.mpr ⟨h,mem_univ _⟩), card_erase_of_mem (mem_univ _),
    card_univ, Fintype.card_fin, Nat.sub_sub, Nat.add_comm 1 1] at hh
  rw [← tot,Nat.add_sub_cancel]
  exact hh

/-- An affine cap on pair multiplicity in terms of the partner's excess. -/
theorem excess_sum {r p c : ℕ} (hB : IsCovering v k t B) (x : Fin v)
    (line : ∀ y, y ≠ x → mult B x y + c*r ≤ p + c*deg B y) :
    deg B x * (k-1) + (v-1)*(c*r) ≤ (v-1)*p + c*(B.card*k - deg B x) := by
  have h := sum_le_sum (s := univ.erase x) fun y hy => line y (mem_erase.mp hy).1
  have tot := sum_erase_add univ (deg B) (mem_univ x)
  rw [total hB] at tot
  rw [sum_add_distrib,sum_add_distrib,others hB,sum_const,sum_const,← mul_sum,
    Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,
    Fintype.card_fin] at h
  rw [← tot,Nat.add_sub_cancel]
  exact h

theorem size_from_degree {b r : ℕ} (hB : IsCovering v k t B)
    (low : ∀ x, r ≤ deg B x) (test : (b-1)*k < v*r) (small : B.card ≤ b) :
    B.card = b := by
  have h := sum_le_sum (s := univ) fun x _ => low x
  rw [sum_const,Nat.nsmul_eq_mul,card_univ,Fintype.card_fin,total hB] at h
  by_contra ne
  exact test.not_ge (h.trans (Nat.mul_le_mul_right k (by omega)))

theorem joint {r : ℕ} (hB : IsCovering v k t B) (low : ∀ z, r ≤ deg B z)
    {x y : Fin v} (ne : y ≠ x) : deg B x + deg B y + (v-2)*r ≤ B.card*k := by
  have hh := point_upper (S := univ.erase x) (f := deg B)
    (fun z _ => low z) (mem_erase.mpr ⟨ne,mem_univ _⟩)
  have h := sum_erase_add univ (deg B) (mem_univ x)
  rw [total hB] at h
  rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,Nat.sub_sub,show 1+1 = (2:ℕ) by rfl] at hh
  omega

theorem lower_triple_excess {b r p : ℕ} (c : ℕ)
    (pair : (p-1)*(k-2) < v-2) (point : (r-1)*(k-1) < (v-1)*p)
    (size : (b-1)*k < v*r) (extra : v*r < b*k)
    (line : ∀ d e q : Fin (b+1), r < d.val → r ≤ e.val →
      d.val + e.val + (v-2)*r ≤ b*k →
      q.val + (v-2)*p ≤ e.val*(k-1) →
      (v-2)*(v-3) + q.val*(k-2) ≤ (d.val*(k-1)-q.val)*(k-2) →
      q.val + c*r ≤ p + c*e.val)
    (test : (v-1)*p + c*(b*k-(r+1)) < (r+1)*(k-1) + (v-1)*(c*r)) :
    LowerBound v k 3 (b+1) := by
  intro B hB
  by_contra! small
  have hp := pairs_three hB pair
  have low := point_min hB hp point
  have sz := size_from_degree hB low size (by omega)
  have some_high : ∃ x, r < deg B x := by
    by_contra! none
    have h := sum_le_sum (s := univ) fun x _ => none x
    rw [total hB,sz,sum_const,Nat.nsmul_eq_mul,card_univ,Fintype.card_fin] at h
    exact extra.not_ge h
  obtain ⟨x,hx⟩ := some_high
  have cap (z) : deg B z ≤ b := (card_le_card (filter_subset _ _)).trans_eq sz
  have hh := excess_sum (p := p) (c := c) (r := r) hB x (by
    intro y ne
    have mq : mult B x y ≤ b := (card_le_card (filter_subset _ _)).trans (cap x)
    have hy := pair_max hB hp ne.symm
    rw [symm B y x] at hy
    exact line ⟨_,Nat.lt_succ_of_le (cap x)⟩ ⟨_,Nat.lt_succ_of_le (cap y)⟩
      ⟨_,Nat.lt_succ_of_le mq⟩ hx (low y) (by simpa [sz] using joint hB low ne) hy (leave_pair hB ne))
  rw [sz] at hh
  have := Nat.mul_le_mul_right (k-1) (show r+1 ≤ deg B x from hx)
  have := Nat.mul_le_mul_left c (show b*k - deg B x ≤ b*k - (r+1) by omega)
  omega

set_option maxRecDepth 4000 in
theorem lower_7_4_3 : LowerBound 7 4 3 12 :=
  lower_triple_excess (r := 6) (p := 3) 2 (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide)

theorem lower_8_5_4 : LowerBound 8 5 4 20 := pointDeletion lower_7_4_3
theorem lower_9_6_5 : LowerBound 9 6 5 30 := pointDeletion lower_8_5_4

set_option maxRecDepth 4000 in
theorem lower_9_5_3 : LowerBound 9 5 3 12 :=
  lower_triple_excess (r := 6) (p := 3) 4 (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) (by decide)

theorem lower_10_6_4 : LowerBound 10 6 4 20 := pointDeletion lower_9_5_3

end LeapsInBounds.Proofs.CoveringDesignLinks
