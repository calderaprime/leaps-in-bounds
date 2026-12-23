module

public import LeapsInBounds.Proofs.BookRamseyRow4.ZP13

@[expose] public section

set_option linter.unusedSectionVars false

/-!
# `(4,13)@34`: zero-page endpoints inside a ten-set

`partner e` is the zero-page partner of a zero-page endpoint `e`; it is an involution (`partner_partner`). In a
ten-set `W`: the zero-page endpoints come in pairs (`E ∩ W` has even size), a vertex outside `W` is adjacent to half of
them (`half_out`), and `|E ∩ W| ≠ 8` (`not_eight`).
-/

namespace LeapsInBounds.Proofs.BookRamseyRow4.C13

open Finset LeapsInBounds.Proofs.BookRamseyWeighted LeapsInBounds.Proofs.BookRamseyRow4.Sign

variable {A : Fin 34 → Fin 34 → ℤ}

/-- The zero-page partner. -/
noncomputable def partner (A : Fin 34 → Fin 34 → ℤ) (e : Fin 34) : Fin 34 :=
  if hz : isZPv A e then hz.choose else e

/-- The zero-page endpoints. -/
def Eset (A : Fin 34 → Fin 34 → ℤ) : Finset (Fin 34) := univ.filter (fun v => isZPv A v)

section

variable (h : Avoiding 3 (13 - 1) A)
include h

theorem partner_spec {e : Fin 34} (hz : isZPv A e) : A e (partner A e) = 1 ∧ common A e (partner A e) = 0 := by
  unfold partner; rw [dite_eq_left hz]; exact hz.choose_spec

theorem partner_unique {e x : Fin 34} (hx : A e x = 1) (cx : common A e x = 0) : x = partner A e := by
  have hz : isZPv A e := ⟨x, hx, cx⟩
  obtain ⟨h1, h2⟩ := partner_spec h hz
  have r := row_a h h1 h2 x
  have dx : deficit 3 (13 - 1) A e x = 3 := by have := red_common h e x hx; omega
  rw [dx] at r
  split_ifs at r with c
  · exact c
  · omega

theorem partner_zp {e : Fin 34} (hz : isZPv A e) : isZPv A (partner A e) := by
  obtain ⟨h1, h2⟩ := partner_spec h hz
  exact ⟨e, by rw [h.symm]; exact h1, by rw [common_comm h]; exact h2⟩

theorem partner_partner {e : Fin 34} (hz : isZPv A e) : partner A (partner A e) = e := by
  obtain ⟨h1, h2⟩ := partner_spec h hz
  exact (partner_unique h (by rw [h.symm]; exact h1) (by rw [common_comm h]; exact h2)).symm

theorem partner_ne {e : Fin 34} (hz : isZPv A e) : partner A e ≠ e := by
  intro c; have := (partner_spec h hz).1; rw [c, h.loopless] at this; norm_num at this

/-- The partner of an endpoint in a ten-set lies in it. -/
theorem partner_mem {a b e : Fin 34} (hab : A a b = 1) (cab : common A a b = 0) (hz : isZPv A e)
    (he : e ∈ Ws A a b) : partner A e ∈ Ws A a b := by
  obtain ⟨h1, h2⟩ := partner_spec h hz
  exact straddle h hab cab h1 h2 he

/-- The sum over the endpoints of a ten-set is invariant under the partner map. -/
theorem sum_partner {a b : Fin 34} (hab : A a b = 1) (cab : common A a b = 0) (f : Fin 34 → ℤ) :
    ∑ e ∈ Eset A ∩ Ws A a b, f (partner A e) = ∑ e ∈ Eset A ∩ Ws A a b, f e := by
  have memE : ∀ e, e ∈ Eset A ∩ Ws A a b → isZPv A e ∧ e ∈ Ws A a b := by
    intro e he; simpa [Eset] using he
  apply sum_nbij' (partner A) (partner A)
  · intro e he
    obtain ⟨z, w⟩ := memE e he
    simp only [Eset, mem_inter, mem_filter, mem_univ, true_and
      ]
    exact ⟨partner_zp h z, partner_mem h hab cab z w⟩
  · intro e he
    obtain ⟨z, w⟩ := memE e he
    simp only [Eset, mem_inter, mem_filter, mem_univ, true_and
      ]
    exact ⟨partner_zp h z, partner_mem h hab cab z w⟩
  · intro e he; exact partner_partner h (memE e he).1
  · intro e he; exact partner_partner h (memE e he).1
  · intro e he; rfl

/-- A vertex outside a ten-set is adjacent to half of its endpoints, and the endpoints come in pairs. -/
theorem half_out {a b w : Fin 34} (hab : A a b = 1) (cab : common A a b = 0) (hw : w ∉ Ws A a b) :
    2 * ∑ e ∈ Eset A ∩ Ws A a b, A w e = ((Eset A ∩ Ws A a b).card : ℤ) := by
  have pt : ∀ e ∈ Eset A ∩ Ws A a b, A w e + A w (partner A e) = 1 := by
    intro e he
    have he' : isZPv A e ∧ e ∈ Ws A a b := by simpa [Eset] using he
    obtain ⟨h1, h2⟩ := partner_spec h he'.1
    have pm := partner_mem h hab cab he'.1 he'.2
    have eq := inside h hab cab h1 h2 he'.2 pm
    have := out_ab h h1 h2 (by rw [eq]; exact hw)
    exact this
  have s := sum_congr rfl pt
  rw [sum_add_distrib, sum_partner h hab cab (fun e => A w e)] at s
  simp at s
  linarith

theorem card_E_even {a b : Fin 34} (hab : A a b = 1) (cab : common A a b = 0) :
    Even (Eset A ∩ Ws A a b).card := by
  -- some vertex lies outside the ten-set
  obtain ⟨w, hw⟩ : ∃ w, w ∉ Ws A a b := by
    by_contra hno; push Not at hno
    have : (univ : Finset (Fin 34)) ⊆ Ws A a b := fun x _ => hno x
    have := card_le_card this
    rw [card_W h hab cab] at this; simp at this
  have := half_out h hab cab hw
  have e : ((Eset A ∩ Ws A a b).card : ℤ) = 2 * ∑ e ∈ Eset A ∩ Ws A a b, A w e := this.symm
  obtain ⟨c, hc⟩ : ∃ c : ℤ, ((Eset A ∩ Ws A a b).card : ℤ) = 2 * c := ⟨_, e⟩
  exact ⟨c.toNat, by omega⟩

/-- `s ≠ 4`: a ten-set does not contain eight zero-page endpoints. -/
theorem not_eight {a b : Fin 34} (hab : A a b = 1) (cab : common A a b = 0) :
    (Eset A ∩ Ws A a b).card ≠ 8 := by
  intro h8
  set W := Ws A a b
  set E := Eset A
  have hU : (W \ E).card = 2 := by
    have := card_sdiff_add_card_inter W E
    rw [card_W h hab cab, inter_comm] at this; omega
  obtain ⟨u, hu⟩ : ∃ u, u ∈ W \ E := by
    have : 0 < (W \ E).card := by omega
    exact card_pos.mp this
  have hu' : u ∈ W ∧ ¬ isZPv A u := by simpa [E, Eset] using hu
  -- the partner of u in W
  have c1 := W_nbr h hab cab hu'.1
  rw [card_eq_one] at c1
  obtain ⟨p, hp⟩ := c1
  have pm : p ∈ Nb A u ∩ W := by rw [hp]; exact mem_singleton_self p
  simp only [Nb, mem_inter, mem_filter, mem_univ, true_and] at pm
  have pE : ¬ isZPv A p := by
    intro pz
    obtain ⟨q1, q2⟩ := partner_spec h pz
    have qm := partner_mem h hab cab pz pm.2
    have := W_unique h hab cab pm.2 hu'.1 (by rw [h.symm]; exact pm.1) qm q1
    rw [this] at q1 q2
    exact hu'.2 ⟨p, pm.1, by rw [common_comm h]; exact q2⟩
  have up : u ≠ p := by intro e; rw [e, h.loopless] at pm; norm_num at pm
  have WU : W \ E = {u, p} := by
    symm; apply eq_of_subset_of_card_le
    · intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hu
      · simp [E, Eset, pE, pm.2]
    · rw [hU, card_pair up]
  -- r_u = 1, so the blue part of u is 2; but it is 0
  have r1 := W_r1 h hab cab hu'.1 hu'.2
  have bs := blue_sum h u
  rw [r1] at bs
  have zero : ∑ y, (1 - A u y) * deficit 3 (13 - 1) A u y = 0 := by
    apply sum_eq_zero; intro y _
    by_cases yW : y ∈ W
    · by_cases yE : isZPv A y
      · obtain ⟨q1, q2⟩ := partner_spec h yE
        have r := row_a h q1 q2 u
        have un : u ≠ partner A y := by
          intro e
          have := partner_zp h yE
          rw [← e] at this
          exact hu'.2 this
        rw [Dsym h, r, ite_eq_right un]; ring
      · have : y ∈ W \ E := by simp [E, Eset, yE, yW]
        rw [WU] at this
        simp only [mem_insert, mem_singleton] at this
        rcases this with rfl | rfl
        · rw [deficit_diag h]; ring
        · rw [pm.1]; ring
    · rw [W_D h hab cab hu'.1 yW]; ring
  omega

end

end LeapsInBounds.Proofs.BookRamseyRow4.C13
