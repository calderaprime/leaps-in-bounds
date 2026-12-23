module

public import LeapsInBounds.Proofs.BookRamseyRow4.DT19

@[expose] public section

/-!
# `(4,19)@45`: no red edge with two pages

Let `xy` have two pages and `u` be one of them. By the page rules the spokes are tight, so `x, y` are
cubic in `H = G[N(u)]`, and `D_xy = 1` uses up the slack on the tight spokes, so their four other neighbours are cubic
too (`mkDT` builds the double tree). Its eight leaves have no neighbours in the tree but their parents: same-side edges
close short cycles, and a cross edge would put the non-tight edge `xy` on a 6-cycle (`DT.cyc_*`, `c6`). So the leaves
need at least `16 - 4 = 12` incidences to the two vertices of `H` outside the tree, which have capacity 6.
-/

namespace LeapsInBounds.Proofs.BookRamseyRow4.C19

open Finset LeapsInBounds.Proofs.BookRamseyWeighted LeapsInBounds.Proofs.BookRamseyRow4.Sign

variable {A : Fin 45 → Fin 45 → ℤ}

section

variable (h : Avoiding 3 (19 - 1) A)
include h

/-- A cubic vertex of `H` with a known neighbour `y`: its other two neighbours. -/
theorem list3 {u v y : Fin 45} (hc : common A u v = 3) (hy : A u y = 1 ∧ A v y = 1) :
    ∃ a b, (∀ m, A u m = 1 ∧ A v m = 1 ↔ m = y ∨ m = a ∨ m = b) ∧ y ≠ a ∧ y ≠ b ∧ a ≠ b := by
  have hcard : (pages A u v).card = 3 := by have := card_pages h u v; rw [hc] at this; exact_mod_cast this
  obtain ⟨p, q, r, hpq, hpr, hqr, hs⟩ := card_eq_three.mp hcard
  have mem : ∀ m, A u m = 1 ∧ A v m = 1 ↔ m = p ∨ m = q ∨ m = r := by
    intro m; rw [← mem_pages h, hs]; simp
  rcases (mem y).mp hy with e | e | e
  · subst e; exact ⟨q, r, mem, hpq, hpr, hqr⟩
  · subst e
    exact ⟨p, r, fun m => by rw [mem]; tauto, Ne.symm hpq, hqr, hpr⟩
  · subst e
    exact ⟨p, q, fun m => by rw [mem]; tauto, Ne.symm hpr, Ne.symm hqr, hpq⟩

/-- Build the double tree of `xy` when its ends and their neighbours are cubic. -/
theorem mkDT {u x y : Fin 45} (hxy : A x y = 1) (hux : A u x = 1) (huy : A u y = 1)
    (hc : ∀ v, A u v = 1 → (v = x ∨ v = y ∨ A x v = 1 ∨ A y v = 1) → common A u v = 3) :
    ∃ D : DT A u, D.x = x ∧ D.y = y := by
  obtain ⟨x1, x2, Px, n_y_x1, n_y_x2, n_x1_x2⟩ := list3 h (hc x hux (Or.inl rfl)) ⟨huy, hxy⟩
  obtain ⟨y1, y2, Py, n_x_y1, n_x_y2, n_y1_y2⟩ := list3 h (hc y huy (Or.inr (Or.inl rfl))) ⟨hux, sy h hxy⟩
  have g1 := (Px x1).mpr (Or.inr (Or.inl rfl))
  have g2 := (Px x2).mpr (Or.inr (Or.inr rfl))
  have g3 := (Py y1).mpr (Or.inr (Or.inl rfl))
  have g4 := (Py y2).mpr (Or.inr (Or.inr rfl))
  obtain ⟨l1, l2, P1, n_x_l1, n_x_l2, n_l1_l2⟩ :=
    list3 h (hc x1 g1.1 (Or.inr (Or.inr (Or.inl g1.2)))) ⟨hux, sy h g1.2⟩
  obtain ⟨l3, l4, P2, n_x_l3, n_x_l4, n_l3_l4⟩ :=
    list3 h (hc x2 g2.1 (Or.inr (Or.inr (Or.inl g2.2)))) ⟨hux, sy h g2.2⟩
  obtain ⟨l5, l6, P3, n_y_l5, n_y_l6, n_l5_l6⟩ :=
    list3 h (hc y1 g3.1 (Or.inr (Or.inr (Or.inr g3.2)))) ⟨huy, sy h g3.2⟩
  obtain ⟨l7, l8, P4, n_y_l7, n_y_l8, n_l7_l8⟩ :=
    list3 h (hc y2 g4.1 (Or.inr (Or.inr (Or.inr g4.2)))) ⟨huy, sy h g4.2⟩
  exact ⟨⟨x, y, x1, x2, y1, y2, l1, l2, l3, l4, l5, l6, l7, l8, Px, Py, P1, P2, P3, P4, n_y_x1, n_y_x2, n_x1_x2,
    n_x_y1, n_x_y2, n_y1_y2, n_x_l1, n_x_l2, n_l1_l2, n_x_l3, n_x_l4, n_l3_l4, n_y_l5, n_y_l6, n_l5_l6, n_y_l7, n_y_l8,
    n_l7_l8⟩, rfl, rfl⟩

/-- The deficiency budget: `Σ_{v ∈ H} (3 - q_v) = r_u ≤ 4`. -/
theorem budget (u : Fin 45) : ∑ v, A u v * (3 - common A u v) ≤ 4 := by
  have le := red_def_le h (reg19 h) u
  have hb : beta 45 3 (19 - 1) 16 = 4 := by norm_num [beta]
  rw [hb] at le
  unfold redDef at le
  have : ∀ v, A u v * deficit 3 (19 - 1) A u v = A u v * (3 - common A u v) := by
    intro v
    rcases h.binary u v with e | e
    · rw [e]; ring
    · rw [e, red_common h u v e]; ring
  rw [sum_congr rfl (fun v _ => this v)] at le
  exact le

theorem budget_nn (u v : Fin 45) : 0 ≤ A u v * (3 - common A u v) := by
  rcases h.binary u v with e | e
  · rw [e]; ring_nf; norm_num
  · rw [e]; have := red3 h e; linarith

/-- A sum over the neighbours of `v` in `H`. -/
theorem psum {u v : Fin 45} {s : Finset (Fin 45)} (hs : ∀ m, A u m = 1 ∧ A v m = 1 ↔ m ∈ s) (f : Fin 45 → ℤ) :
    ∑ m, A u m * A v m * f m = ∑ m ∈ s, f m := by
  rw [← sum_filter_add_sum_filter_not univ (fun m => m ∈ s)]
  have e1 : univ.filter (fun m => m ∈ s) = s := by ext m; simp
  have z : ∑ m ∈ univ.filter (fun m => m ∉ s), A u m * A v m * f m = 0 := by
    apply sum_eq_zero; intro m hm
    simp only [mem_filter, mem_univ, true_and] at hm
    rcases h.binary u m with e | e
    · rw [e]; ring
    · rcases h.binary v m with e' | e'
      · rw [e']; ring
      · exact absurd ((hs m).mp ⟨e, e'⟩) hm
  rw [z, add_zero, e1]
  apply sum_congr rfl; intro m hm
  obtain ⟨a1, a2⟩ := (hs m).mpr hm
  rw [a1, a2]; ring

theorem common_eq {u v : Fin 45} : common A u v = ∑ m, A u m * A v m * 1 := by
  unfold common; apply sum_congr rfl; intro m _; rw [h.symm m v]; ring

set_option maxHeartbeats 1000000 in
/-- **Step 3.** No red edge has exactly two pages. -/
theorem no_two_page {x y : Fin 45} (hxy : A x y = 1) (c2 : common A x y = 2) : False := by
  have hreg := reg19 h
  obtain ⟨u, hu⟩ := some_page h (by omega : (1 : ℤ) ≤ common A x y)
  obtain ⟨u', hu', hne⟩ := other_page h hu (by omega)
  have ps := page_slack h hreg (by norm_num) (by norm_num) hxy hu hu' (Ne.symm hne)
  have D1 := Dnn19 h x u; have D2 := Dnn19 h x u'; have D3 := Dnn19 h y u; have D4 := Dnn19 h y u'
  have D5 := Dnn19 h u u'
  have hu2 := (mem_pages h).mp hu
  have hux : A u x = 1 := sy h hu2.1
  have huy : A u y = 1 := sy h hu2.2
  have cux : common A u x = 3 := by rw [red_common h u x hux, Dsym19 h u x]; linarith
  have cuy : common A u y = 3 := by rw [red_common h u y huy, Dsym19 h u y]; linarith
  have Dxy : deficit 3 (19 - 1) A x y = 1 := by have := red_common h x y hxy; linarith
  -- the neighbours of `x` and `y` in `H` are cubic
  have hc : ∀ v, A u v = 1 → (v = x ∨ v = y ∨ A x v = 1 ∨ A y v = 1) → common A u v = 3 := by
    intro v huv hv
    rcases hv with rfl | rfl | hv | hv
    · exact cux
    · exact cuy
    · by_cases vy : v = y
      · subst vy; exact cuy
      · have hy : y ∈ pages A u x := (mem_pages h).mpr ⟨huy, hxy⟩
        have hv' : v ∈ pages A u x := (mem_pages h).mpr ⟨huv, hv⟩
        have := page_slack h hreg (by norm_num) (by norm_num) hux hy hv' (Ne.symm vy)
        have := Dnn19 h u y; have := Dnn19 h x v; have := Dnn19 h y v; have := Dnn19 h u v
        rw [red_common h u v huv]; linarith
    · by_cases vx : v = x
      · subst vx; exact cux
      · have hx : x ∈ pages A u y := (mem_pages h).mpr ⟨hux, sy h hxy⟩
        have hv' : v ∈ pages A u y := (mem_pages h).mpr ⟨huv, hv⟩
        have := page_slack h hreg (by norm_num) (by norm_num) huy hx hv' (Ne.symm vx)
        have := Dnn19 h u x; have := Dnn19 h y v; have := Dnn19 h x v; have := Dnn19 h u v
        have Dyx : deficit 3 (19 - 1) A y x = 1 := by rw [Dsym19 h]; exact Dxy
        rw [red_common h u v huv]; linarith
  obtain ⟨D, hDx, hDy⟩ := mkDT h hxy hux huy hc
  have nt : common A D.x D.y ≠ 3 := by rw [hDx, hDy, c2]; norm_num
  -- the leaves: their neighbours in `H` are their parents or outside the tree
  have leaf : ∀ ℓ ∈ [D.l1, D.l2, D.l3, D.l4, D.l5, D.l6, D.l7, D.l8].toFinset, ∃ p, A u p = 1 ∧ A ℓ p = 1 ∧
      ∀ m, A u m = 1 → A ℓ m = 1 → m = p ∨ m ∉ D.T := by
    intro ℓ hℓ
    simp only [List.toFinset_cons, List.toFinset_nil, insert_empty, mem_insert, mem_singleton] at hℓ
    have P1 := D.P1; have P2 := D.P2; have P3 := D.P3; have P4 := D.P4
    rcases hℓ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨a, b⟩ := (P1 D.l1).mpr (Or.inr (Or.inl rfl))
      refine ⟨D.x1, ?_, sy h b, fun m hum hlm => ?_⟩
      · obtain ⟨a', -⟩ := (D.Px D.x1).mpr (Or.inr (Or.inl rfl)); exact a'
      rcases D.nb_l1 h hum hlm with e | e | e | e | e | e
      · exact Or.inl e
      · subst e; exact (nt (D.cyc_l1_l5 h hlm).1).elim
      · subst e; exact (nt (D.cyc_l1_l6 h hlm).1).elim
      · subst e; exact (nt (D.cyc_l1_l7 h hlm).1).elim
      · subst e; exact (nt (D.cyc_l1_l8 h hlm).1).elim
      · exact Or.inr e
    · obtain ⟨a, b⟩ := (P1 D.l2).mpr (Or.inr (Or.inr rfl))
      refine ⟨D.x1, ?_, sy h b, fun m hum hlm => ?_⟩
      · obtain ⟨a', -⟩ := (D.Px D.x1).mpr (Or.inr (Or.inl rfl)); exact a'
      rcases D.nb_l2 h hum hlm with e | e | e | e | e | e
      · exact Or.inl e
      · subst e; exact (nt (D.cyc_l2_l5 h hlm).1).elim
      · subst e; exact (nt (D.cyc_l2_l6 h hlm).1).elim
      · subst e; exact (nt (D.cyc_l2_l7 h hlm).1).elim
      · subst e; exact (nt (D.cyc_l2_l8 h hlm).1).elim
      · exact Or.inr e
    · obtain ⟨a, b⟩ := (P2 D.l3).mpr (Or.inr (Or.inl rfl))
      refine ⟨D.x2, ?_, sy h b, fun m hum hlm => ?_⟩
      · obtain ⟨a', -⟩ := (D.Px D.x2).mpr (Or.inr (Or.inr rfl)); exact a'
      rcases D.nb_l3 h hum hlm with e | e | e | e | e | e
      · exact Or.inl e
      · subst e; exact (nt (D.cyc_l3_l5 h hlm).1).elim
      · subst e; exact (nt (D.cyc_l3_l6 h hlm).1).elim
      · subst e; exact (nt (D.cyc_l3_l7 h hlm).1).elim
      · subst e; exact (nt (D.cyc_l3_l8 h hlm).1).elim
      · exact Or.inr e
    · obtain ⟨a, b⟩ := (P2 D.l4).mpr (Or.inr (Or.inr rfl))
      refine ⟨D.x2, ?_, sy h b, fun m hum hlm => ?_⟩
      · obtain ⟨a', -⟩ := (D.Px D.x2).mpr (Or.inr (Or.inr rfl)); exact a'
      rcases D.nb_l4 h hum hlm with e | e | e | e | e | e
      · exact Or.inl e
      · subst e; exact (nt (D.cyc_l4_l5 h hlm).1).elim
      · subst e; exact (nt (D.cyc_l4_l6 h hlm).1).elim
      · subst e; exact (nt (D.cyc_l4_l7 h hlm).1).elim
      · subst e; exact (nt (D.cyc_l4_l8 h hlm).1).elim
      · exact Or.inr e
    · obtain ⟨a, b⟩ := (P3 D.l5).mpr (Or.inr (Or.inl rfl))
      refine ⟨D.y1, ?_, sy h b, fun m hum hlm => ?_⟩
      · obtain ⟨a', -⟩ := (D.Py D.y1).mpr (Or.inr (Or.inl rfl)); exact a'
      rcases D.nb_l5 h hum hlm with e | e | e | e | e | e
      · exact Or.inl e
      · subst e; exact (nt (D.cyc_l1_l5 h (sy h hlm)).1).elim
      · subst e; exact (nt (D.cyc_l2_l5 h (sy h hlm)).1).elim
      · subst e; exact (nt (D.cyc_l3_l5 h (sy h hlm)).1).elim
      · subst e; exact (nt (D.cyc_l4_l5 h (sy h hlm)).1).elim
      · exact Or.inr e
    · obtain ⟨a, b⟩ := (P3 D.l6).mpr (Or.inr (Or.inr rfl))
      refine ⟨D.y1, ?_, sy h b, fun m hum hlm => ?_⟩
      · obtain ⟨a', -⟩ := (D.Py D.y1).mpr (Or.inr (Or.inl rfl)); exact a'
      rcases D.nb_l6 h hum hlm with e | e | e | e | e | e
      · exact Or.inl e
      · subst e; exact (nt (D.cyc_l1_l6 h (sy h hlm)).1).elim
      · subst e; exact (nt (D.cyc_l2_l6 h (sy h hlm)).1).elim
      · subst e; exact (nt (D.cyc_l3_l6 h (sy h hlm)).1).elim
      · subst e; exact (nt (D.cyc_l4_l6 h (sy h hlm)).1).elim
      · exact Or.inr e
    · obtain ⟨a, b⟩ := (P4 D.l7).mpr (Or.inr (Or.inl rfl))
      refine ⟨D.y2, ?_, sy h b, fun m hum hlm => ?_⟩
      · obtain ⟨a', -⟩ := (D.Py D.y2).mpr (Or.inr (Or.inr rfl)); exact a'
      rcases D.nb_l7 h hum hlm with e | e | e | e | e | e
      · exact Or.inl e
      · subst e; exact (nt (D.cyc_l1_l7 h (sy h hlm)).1).elim
      · subst e; exact (nt (D.cyc_l2_l7 h (sy h hlm)).1).elim
      · subst e; exact (nt (D.cyc_l3_l7 h (sy h hlm)).1).elim
      · subst e; exact (nt (D.cyc_l4_l7 h (sy h hlm)).1).elim
      · exact Or.inr e
    · obtain ⟨a, b⟩ := (P4 D.l8).mpr (Or.inr (Or.inr rfl))
      refine ⟨D.y2, ?_, sy h b, fun m hum hlm => ?_⟩
      · obtain ⟨a', -⟩ := (D.Py D.y2).mpr (Or.inr (Or.inr rfl)); exact a'
      rcases D.nb_l8 h hum hlm with e | e | e | e | e | e
      · exact Or.inl e
      · subst e; exact (nt (D.cyc_l1_l8 h (sy h hlm)).1).elim
      · subst e; exact (nt (D.cyc_l2_l8 h (sy h hlm)).1).elim
      · subst e; exact (nt (D.cyc_l3_l8 h (sy h hlm)).1).elim
      · subst e; exact (nt (D.cyc_l4_l8 h (sy h hlm)).1).elim
      · exact Or.inr e
  -- counting
  set Lf := [D.l1, D.l2, D.l3, D.l4, D.l5, D.l6, D.l7, D.l8].toFinset with hLf
  set Nu := univ.filter (fun m => A u m = 1) with hNu
  set C := Nu \ D.T with hC
  have LT : Lf ⊆ D.T := by
    intro m hm; rw [D.mem_T]; simp only [hLf, List.toFinset_cons, List.toFinset_nil, insert_empty, mem_insert,
      mem_singleton] at hm; tauto
  have TN : D.T ⊆ Nu := by
    intro m hm
    rw [D.mem_T] at hm
    simp only [hNu, mem_filter, mem_univ, true_and]
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ((D.Py D.x).mpr (Or.inl rfl)).1
    · exact ((D.Px D.y).mpr (Or.inl rfl)).1
    · exact ((D.Px D.x1).mpr (Or.inr (Or.inl rfl))).1
    · exact ((D.Px D.x2).mpr (Or.inr (Or.inr rfl))).1
    · exact ((D.Py D.y1).mpr (Or.inr (Or.inl rfl))).1
    · exact ((D.Py D.y2).mpr (Or.inr (Or.inr rfl))).1
    · exact ((D.P1 D.l1).mpr (Or.inr (Or.inl rfl))).1
    · exact ((D.P1 D.l2).mpr (Or.inr (Or.inr rfl))).1
    · exact ((D.P2 D.l3).mpr (Or.inr (Or.inl rfl))).1
    · exact ((D.P2 D.l4).mpr (Or.inr (Or.inr rfl))).1
    · exact ((D.P3 D.l5).mpr (Or.inr (Or.inl rfl))).1
    · exact ((D.P3 D.l6).mpr (Or.inr (Or.inr rfl))).1
    · exact ((D.P4 D.l7).mpr (Or.inr (Or.inl rfl))).1
    · exact ((D.P4 D.l8).mpr (Or.inr (Or.inr rfl))).1
  have cardN : Nu.card = 16 := by
    have := reg19 h u
    unfold deg at this
    have e : ∑ m, A u m = (Nu.card : ℤ) := by
      rw [card_filter]; push_cast; apply sum_congr rfl; intro m _
      rcases h.binary u m with e | e <;> simp [e]
    rw [e] at this; exact_mod_cast this
  have cardL : Lf.card = 8 := by
    rw [hLf, List.toFinset_card_of_nodup]
    · rfl
    · have nd := D.nodup h
      simp only [List.nodup_cons] at nd ⊢
      tauto
  have cardC : C.card = 2 := by
    rw [hC, card_sdiff_of_subset TN, cardN, D.card h]
  -- the leaves are short of 12 incidences
  have bud : ∑ ℓ ∈ Lf, (3 - common A u ℓ) ≤ 4 := by
    have b := budget h u
    have : ∑ ℓ ∈ Lf, (3 - common A u ℓ) = ∑ ℓ ∈ Lf, A u ℓ * (3 - common A u ℓ) := by
      apply sum_congr rfl; intro ℓ hℓ
      have := TN (LT hℓ); simp only [hNu, mem_filter, mem_univ, true_and] at this; rw [this]; ring
    rw [this]
    calc ∑ ℓ ∈ Lf, A u ℓ * (3 - common A u ℓ) ≤ ∑ v, A u v * (3 - common A u v) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun v _ _ => budget_nn h u v)
      _ ≤ 4 := b
  have per : ∀ ℓ ∈ Lf, common A u ℓ ≤ 1 + ∑ m ∈ C, A ℓ m := by
    intro ℓ hℓ
    obtain ⟨p, hup, hlp, hnb⟩ := leaf ℓ hℓ
    rw [common_eq h]
    have pt : ∀ m, A u m * A ℓ m * 1 ≤ (if m = p then 1 else 0) + (if m ∈ C then A ℓ m else 0) := by
      intro m
      rcases h.binary u m with e | e
      · rw [e]; have := Ann h ℓ m; split_ifs <;> linarith
      · rcases h.binary ℓ m with e' | e'
        · rw [e']; split_ifs <;> norm_num
        · rcases hnb m e e' with q | q
          · subst q; rw [e, e', ite_eq_left rfl]; split_ifs <;> norm_num
          · have mC : m ∈ C := by
              simp only [hC, mem_sdiff, hNu, mem_filter, mem_univ, true_and]; exact ⟨e, q⟩
            rw [e, e', ite_eq_left mC]; split_ifs <;> norm_num
    calc ∑ m, A u m * A ℓ m * 1 ≤ ∑ m, ((if m = p then 1 else 0) + (if m ∈ C then A ℓ m else 0)) :=
          sum_le_sum (fun m _ => pt m)
      _ = 1 + ∑ m ∈ C, A ℓ m := by
          rw [sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ p), sum_ite_mem, univ_inter]
  have cap : ∀ m ∈ C, ∑ ℓ ∈ Lf, A ℓ m ≤ 3 := by
    intro m hm
    have hm' : A u m = 1 := by
      simp only [hC, mem_sdiff, hNu, mem_filter, mem_univ, true_and] at hm; exact hm.1
    have := red3 h hm'
    rw [common_eq h] at this
    calc ∑ ℓ ∈ Lf, A ℓ m = ∑ ℓ ∈ Lf, A u ℓ * A m ℓ * 1 := by
          apply sum_congr rfl; intro ℓ hℓ
          have := TN (LT hℓ); simp only [hNu, mem_filter, mem_univ, true_and] at this
          rw [this, h.symm ℓ m]; ring
      _ ≤ ∑ ℓ, A u ℓ * A m ℓ * 1 :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _)
            (fun ℓ _ _ => by have := Ann h u ℓ; have := Ann h m ℓ; positivity)
      _ ≤ 3 := this
  have s1 := sum_le_sum per
  rw [sum_add_distrib, sum_const, cardL, sum_comm] at s1
  have s2 := sum_le_sum cap
  rw [sum_const, cardC] at s2
  have : ∑ ℓ ∈ Lf, (3 - common A u ℓ) = 24 - ∑ ℓ ∈ Lf, common A u ℓ := by
    rw [sum_sub_distrib, sum_const, cardL]; norm_num
  simp only [nsmul_eq_mul] at s1 s2
  push_cast at s1 s2
  linarith

end

end LeapsInBounds.Proofs.BookRamseyRow4.C19
