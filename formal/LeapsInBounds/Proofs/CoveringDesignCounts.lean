module

public import LeapsInBounds.Proofs.CoveringDesignLift
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! Incidence counts for arbitrary families of blocks on a finite point set. -/
@[expose] public section
namespace LeapsInBounds.Proofs.CoveringDesignCounts
open Finset LeapsInBounds.CoveringDesign
variable {v k t : ℕ} {B : Finset (Finset (Fin v))}

def rows (B : Finset (Finset (Fin v))) (x : Fin v) := B.filter (x ∈ ·)

def deg (B : Finset (Finset (Fin v))) (x : Fin v) := (rows B x).card

def mult (B : Finset (Finset (Fin v))) (x y : Fin v) := deg (rows B x) y

@[simp] theorem mem_rows {a : Finset (Fin v)} {x : Fin v} :
    a ∈ rows B x ↔ a ∈ B ∧ x ∈ a := mem_filter

theorem swap (B : Finset (Finset (Fin v))) (x y : Fin v) :
    rows (rows B x) y = rows (rows B y) x := by ext; simp [and_comm, and_left_comm]

theorem symm (B : Finset (Finset (Fin v))) (x y : Fin v) : mult B x y = mult B y x :=
  congrArg card (swap B x y)

theorem sum_deg (B : Finset (Finset (Fin v))) (S : Finset (Fin v)) :
    ∑ x ∈ S, deg B x = ∑ a ∈ B, (S ∩ a).card := by
  simp only [deg, rows, card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => by rw [← card_filter, filter_mem_eq_inter]

theorem total (hB : IsCovering v k t B) : ∑ x, deg B x = B.card * k := by
  rw [sum_deg]
  exact sum_const_nat fun a ha => by rw [univ_inter, hB.1 a ha]

theorem others (hB : IsCovering v k t B) (x : Fin v) :
    ∑ y ∈ univ.erase x, mult B x y = deg B x * (k - 1) := by
  unfold mult
  rw [sum_deg]
  apply sum_const_nat
  intro a ha
  obtain ⟨h, hx⟩ := mem_rows.mp ha
  rw [show univ.erase x ∩ a = a.erase x by ext; simp, card_erase_of_mem hx, hB.1 a h]

theorem point_upper {α : Type} [DecidableEq α] {S : Finset α} {f : α → ℕ}
    {m : ℕ} (h : ∀ x ∈ S, m ≤ f x) {x} (hx : x ∈ S) :
    f x + (S.card - 1) * m ≤ ∑ y ∈ S, f y := by
  have hh := sum_le_sum (s := S.erase x) (fun y hy => h y (mem_erase.mp hy).2)
  rw [sum_const, Nat.nsmul_eq_mul, card_erase_of_mem hx] at hh
  rw [← sum_erase_add _ f hx, add_comm]
  exact Nat.add_le_add_right hh _

def Pairs (B : Finset (Finset (Fin v))) (p : ℕ) : Prop :=
  ∀ x y, y ≠ x → p ≤ mult B x y

theorem pairs_two (hB : IsCovering v k 2 B) : Pairs B 1 := by
  intro x y ne
  obtain ⟨a,ha,s⟩ := hB.2 {y,x} (card_pair_eq_two_iff.mpr ne)
  exact card_pos.mpr ⟨a, mem_rows.mpr ⟨mem_rows.mpr ⟨ha, s (by simp)⟩, s (by simp)⟩⟩

theorem pairs_three {p : ℕ} (hB : IsCovering v k 3 B)
    (test : (p - 1) * (k - 2) < v - 2) : Pairs B p := by
  intro x y ne
  let S := (univ.erase x).erase y
  have sz : S.card = v - 2 := by
    unfold S
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne,mem_univ _⟩),
      card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    omega
  have low (z) (hz : z ∈ S) : 1 ≤ deg (rows (rows B x) y) z := by
    have nz := (mem_erase.mp hz).1
    have nx := (mem_erase.mp (mem_erase.mp hz).2).1
    obtain ⟨a,ha,s⟩ := hB.2 (insert z {y,x}) (by
      rw [card_insert_of_notMem (by simp [nz,nx]),card_pair_eq_two_iff.mpr ne])
    exact card_pos.mpr ⟨a, mem_rows.mpr ⟨mem_rows.mpr ⟨mem_rows.mpr
      ⟨ha,s (by simp)⟩,s (by simp)⟩,s (by simp)⟩⟩
  have hi (a) (ha : a ∈ rows (rows B x) y) : (S ∩ a).card = k - 2 := by
    obtain ⟨ha', hy⟩ := mem_rows.mp ha
    obtain ⟨h,hx⟩ := mem_rows.mp ha'
    rw [show S ∩ a = (a.erase x).erase y by ext; simp [S],
      card_erase_of_mem (mem_erase.mpr ⟨ne, hy⟩), card_erase_of_mem hx, hB.1 a h]
    omega
  have h := sum_le_sum low
  rw [sum_const, Nat.nsmul_eq_mul, mul_one, sz, sum_deg, sum_const_nat hi] at h
  by_contra! small
  exact test.not_ge (h.trans (Nat.mul_le_mul_right _ (show mult B x y ≤ p - 1 by omega)))

theorem point_min {p r : ℕ} (hB : IsCovering v k t B) (hp : Pairs B p)
    (test : (r - 1) * (k - 1) < (v - 1) * p) (x : Fin v) : r ≤ deg B x := by
  have h := sum_le_sum (s := univ.erase x) fun y hy => hp x y (mem_erase.mp hy).1
  rw [sum_const, Nat.nsmul_eq_mul, card_erase_of_mem (mem_univ _), card_univ,
      Fintype.card_fin, others hB] at h
  by_contra! small
  exact test.not_ge (h.trans (Nat.mul_le_mul_right _ (by omega)))

theorem point_max {r : ℕ} (hB : IsCovering v k t B) (low : ∀ x, r ≤ deg B x)
    (x : Fin v) : deg B x + (v - 1) * r ≤ B.card * k := by
  have h := point_upper (S := univ) (f := deg B) (fun y _ => low y) (mem_univ x)
  rwa [total hB,card_univ,Fintype.card_fin] at h

theorem pair_max {p : ℕ} (hB : IsCovering v k t B) (hp : Pairs B p)
    {x y : Fin v} (ne : y ≠ x) : mult B x y + (v - 2) * p ≤ deg B x * (k - 1) := by
  have h := point_upper (S := univ.erase x) (f := mult B x)
    (fun z hz => hp x z (mem_erase.mp hz).1) (mem_erase.mpr ⟨ne, mem_univ _⟩)
  rwa [others hB,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,Nat.sub_sub] at h

end LeapsInBounds.Proofs.CoveringDesignCounts
