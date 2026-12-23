module

public import LeapsInBounds.Proofs.CoveringDesignLinks

/-!
# A small link and the blocks that complete it

Fix a point x and one block A through it. Write M = A − {x}.
Suppose the other blocks P through x contain every point outside A.
For each y outside A the blocks Z through y but off x must complete
the pair coverage of M left by P. Each such block pays y a share
of 60 divided by the number of points it contains outside A.
-/
@[expose] public section
namespace LeapsInBounds.Proofs.CoveringDesignSmall
open Finset LeapsInBounds.CoveringDesign CoveringDesignCounts CoveringDesignLinks
variable {v : ℕ} {P Z : Finset (Finset (Fin v))} {M : Finset (Fin v)}

def Covers (M : Finset (Fin v)) (P Z : Finset (Finset (Fin v))) : Prop :=
  ∀ z ∈ M, ∀ w ∈ M, z ≠ w → ∃ a ∈ P ∪ Z, z ∈ a ∧ w ∈ a

def pay (k : ℕ) (M : Finset (Fin v)) (a : Finset (Fin v)) :=
  60 / (k - (M ∩ a).card)

/-- Counting partners of z inside M forces an occurrence off the link. -/
private theorem touches (cov : Covers M P Z) (big : 4 < M.card)
    (thin : ∀ a ∈ P, (M ∩ a).card ≤ 3)
    (few : ∀ z ∈ M, deg P z = 1 ∨ (deg P z ≤ 2 ∧ ∀ a ∈ P, (M ∩ a).card ≤ 2))
    (z) (hz : z ∈ M) : 1 ≤ deg Z z := by
  by_contra! low
  have bound (w) (hw : w ∈ M.erase z) : 1 ≤ deg (rows P z) w := by
    obtain ⟨ne,hw'⟩ := mem_erase.mp hw
    obtain ⟨a,ha,hz',ha'⟩ := cov z hz w hw' ne.symm
    rcases mem_union.mp ha with h|h
    · exact card_pos.mpr ⟨a,mem_rows.mpr ⟨mem_rows.mpr ⟨h,hz'⟩,ha'⟩⟩
    · exact (low.not_ge (card_pos.mpr ⟨a,mem_rows.mpr ⟨h,hz'⟩⟩)).elim
  have le := sum_le_sum bound
  rw [sum_const,Nat.nsmul_eq_mul,mul_one,card_erase_of_mem hz,sum_deg] at le
  have num (h : ℕ) (lim : ∀ a ∈ P, (M ∩ a).card ≤ h) :
      M.card - 1 ≤ deg P z * (h-1) := by
    refine le.trans ?_
    have c (a) (ha : a ∈ rows P z) : (M.erase z ∩ a).card ≤ h-1 := by
      obtain ⟨hb,hza⟩ := mem_rows.mp ha
      rw [show M.erase z ∩ a = (M ∩ a).erase z by ext; simp,
        card_erase_of_mem (mem_inter.mpr ⟨hz,hza⟩)]
      exact Nat.sub_le_sub_right (lim a hb) 1
    simpa [deg] using sum_le_sum c
  rcases few z hz with h|⟨h,h'⟩
  · have := num 3 thin
    omega
  · have := num 2 h'
    omega

private theorem forced (cov : Covers M P Z) {z : Fin v} (hz : z ∈ M)
    {a b : Finset (Fin v)} (ha : rows P z = {a}) (hb : rows Z z = {b}) :
    M \ a ⊆ b := by
  intro w hw
  obtain ⟨hw',na⟩ := mem_sdiff.mp hw
  have za : z ∈ a := (mem_rows.mp (show a ∈ rows P z by simp [ha])).2
  obtain ⟨c,hc,hz',hwc⟩ := cov z hz w hw' (by rintro rfl; contradiction)
  rcases mem_union.mp hc with h|h
  · have hc' : c ∈ rows P z := mem_rows.mpr ⟨h,hz'⟩
    rw [ha,mem_singleton] at hc'
    exact (na (hc' ▸ hwc)).elim
  · have hc' : c ∈ rows Z z := mem_rows.mpr ⟨h,hz'⟩
    rw [hb,mem_singleton] at hc'
    exact hc' ▸ hwc

private theorem singleton_cost (cov : Covers M P Z) (sz : M.card = 6)
    (thin : ∀ a ∈ P, (M ∩ a).card ≤ 3)
    (uniform : ∀ z ∈ M, deg P z = 1)
    (pos : ∀ z ∈ M, 1 ≤ deg Z z)
    (cap : Z.card ≤ 2 ∨ (Z.card = 3 ∧ ∀ a ∈ P, (M ∩ a).card ≤ 2))
    {z} (hz : z ∈ M) (one : deg Z z = 1) : 46 ≤ ∑ b ∈ Z, pay 7 M b := by
  obtain ⟨a,ha⟩ := card_eq_one.mp (uniform z hz)
  obtain ⟨b,hb⟩ := card_eq_one.mp one
  obtain ⟨haP,hza⟩ := mem_rows.mp (show a ∈ rows P z by simp [ha])
  obtain ⟨hbZ,hzb⟩ := mem_rows.mp (show b ∈ rows Z z by simp [hb])
  have sub := forced cov hz ha hb
  have bc : (M ∩ b).card ≤ 6 := (card_le_card inter_subset_left).trans_eq sz
  have cheap (c) (_ : c ∈ Z.erase b) : 8 ≤ pay 7 M c := by
    have h := (card_le_card (show M ∩ c ⊆ M from inter_subset_left)).trans_eq sz
    unfold pay
    have test : ∀ i : Fin 7, 8 ≤ 60 / (7 - i.val) := by decide
    exact test ⟨_,Nat.lt_succ_of_le h⟩
  have paid := sum_le_sum cheap
  rw [sum_const,Nat.nsmul_eq_mul,card_erase_of_mem hbZ] at paid
  by_cases all : M ⊆ b
  · rw [← sum_erase_add Z _ hbZ]
    have high : pay 7 M b = 60 := by simp [pay,inter_eq_left.mpr all,sz]
    omega
  obtain ⟨w,hw,nw⟩ := not_subset.mp all
  have wa : w ∈ a := by by_contra no; exact nw (sub (mem_sdiff.mpr ⟨hw,no⟩))
  rcases cap with two|⟨three,h2⟩
  · have h : rows Z w ⊆ Z.erase b := by
      intro c hc
      obtain ⟨h,h'⟩ := mem_rows.mp hc
      exact mem_erase.mpr ⟨by rintro rfl; contradiction,h⟩
    have small := card_le_card h
    rw [card_erase_of_mem hbZ] at small
    have one' : (rows Z w).card = 1 := le_antisymm (by omega) (pos w hw)
    obtain ⟨c,hc⟩ := card_eq_one.mp one'
    have ha' : rows P w = {a} := by
      symm
      apply eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_rows.mpr ⟨haP,wa⟩))
      rw [card_singleton]
      exact (uniform w hw).le
    have sub' := forced cov hw ha' hc
    have hbc : c ∈ Z.erase b := h (by simp [hc])
    have big (u) (hu : u ∈ M) :
        1 + (if u ∈ a then 0 else 1) ≤ deg Z u := by
      split
      · exact pos _ hu
      · rename_i no
        have q := mem_sdiff.mpr ⟨hu,no⟩
        exact one_lt_card.mpr ⟨c,mem_rows.mpr ⟨(mem_erase.mp hbc).2,sub' q⟩,
          b,mem_rows.mpr ⟨hbZ,sub q⟩,(mem_erase.mp hbc).1⟩
    have hh := sum_le_sum big
    rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,mul_one,sum_deg,sz] at hh
    have eq : ∑ u ∈ M, (if u ∈ a then 0 else 1 : ℕ) = (M \ a).card := by
      rw [← filter_notMem_eq_sdiff,card_filter]; simp
    rw [eq] at hh
    have hma := card_sdiff_add_card_inter M a
    have smallA := thin a haP
    have line (u) (_ : u ∈ Z) : 10*(M ∩ u).card ≤ pay 7 M u + 20 := by
      have hu := (card_le_card (show M ∩ u ⊆ M from inter_subset_left)).trans_eq sz
      exact (by decide : ∀ i : Fin 7, 10*i.val ≤ 60/(7-i.val)+20)
        ⟨_,Nat.lt_succ_of_le hu⟩
    have l := sum_le_sum line
    rw [← mul_sum,sum_add_distrib,sum_const,Nat.nsmul_eq_mul] at l
    omega
  · have sub'' : insert z (M \ a) ⊆ M ∩ b := insert_subset (mem_inter.mpr ⟨hz,hzb⟩)
      (fun u hu => mem_inter.mpr ⟨(mem_sdiff.mp hu).1,sub hu⟩)
    have lo := card_le_card sub''
    rw [card_insert_of_notMem (by simp [hza])] at lo
    have hma := card_sdiff_add_card_inter M a
    have smallA := h2 a haP
    have hi : 30 ≤ pay 7 M b :=
      (by decide : ∀ i : Fin 7, 5 ≤ i.val → 30 ≤ 60/(7-i.val))
        ⟨_,Nat.lt_succ_of_le bc⟩ (by dsimp; omega)
    rw [← sum_erase_add Z _ hbZ]
    omega

/-- Two incidences at every point already force enough total payment.
Otherwise use a point that occurs in exactly one completing block. -/
theorem six_cost (cov : Covers M P Z) (sz : M.card = 6)
    (thin : ∀ a ∈ P, (M ∩ a).card ≤ 3)
    (uniform : ∀ z ∈ M, deg P z = 1)
    (cap : Z.card ≤ 2 ∨ (Z.card = 3 ∧ ∀ a ∈ P, (M ∩ a).card ≤ 2)) :
    46 ≤ ∑ b ∈ Z, pay 7 M b := by
  have pos := touches cov (by omega) thin (fun z hz => .inl (uniform z hz))
  by_cases few : ∃ z ∈ M, deg Z z = 1
  · obtain ⟨z,hz,eq⟩ := few
    exact singleton_cost cov sz thin uniform pos cap hz eq
  have two (z) (hz : z ∈ M) : 2 ≤ deg Z z := by
    have := pos z hz
    have n : deg Z z ≠ 1 := fun e => few ⟨z,hz,e⟩
    omega
  have h := sum_le_sum two
  rw [sum_const,Nat.nsmul_eq_mul,sz,sum_deg] at h
  have line (u) (_ : u ∈ Z) : 4*(M ∩ u).card ≤ pay 7 M u := by
    have hu := (card_le_card (show M ∩ u ⊆ M from inter_subset_left)).trans_eq sz
    exact (by decide : ∀ i : Fin 7, 4*i.val ≤ 60/(7-i.val)) ⟨_,Nat.lt_succ_of_le hu⟩
  have l := sum_le_sum line
  rw [← mul_sum] at l
  omega

theorem five_cost (cov : Covers M P Z) (sz : M.card = 5)
    (thin : ∀ a ∈ P, (M ∩ a).card ≤ 2) (few : ∀ z ∈ M, deg P z ≤ 2)
    (cap : Z.card ≤ 1) : 60 ≤ ∑ b ∈ Z, pay 6 M b := by
  have pos := touches cov (by omega) (fun a ha => (thin a ha).trans (by decide))
    (fun z hz => .inr ⟨few z hz,thin⟩)
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < M.card by omega)
  obtain ⟨b,hb⟩ := card_pos.mp (pos z hz)
  have h : Z = {b} := by
    symm
    exact eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_rows.mp hb).1)
      (by rw [card_singleton]; exact cap)
  have sub : M ⊆ b := by
    intro w hw
    obtain ⟨c,hc⟩ := card_pos.mp (pos w hw)
    obtain ⟨hc',h'⟩ := mem_rows.mp hc
    rw [h,mem_singleton] at hc'
    exact hc' ▸ h'
  simp [h,pay,inter_eq_left.mpr sub,sz]

end LeapsInBounds.Proofs.CoveringDesignSmall
