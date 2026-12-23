module

public import LeapsInBounds.Proofs.BookRamseyRow4.One19

@[expose] public section

/-!
# `(4,19)@45`: no red edge with one page

See `One19` for the structure: the triangle `u, x, y` of one-page edges, the closed cubic `K = N(u) ∖ {x, y}` of
fourteen vertices, masks of exactly six vertices of `K`, and `84` ordered mask–edge incidences against at most `56`.
-/

namespace LeapsInBounds.Proofs.BookRamseyRow4.C19

open Finset LeapsInBounds.Proofs.BookRamseyWeighted LeapsInBounds.Proofs.BookRamseyRow4.Sign

variable {A : Fin 45 → Fin 45 → ℤ}

section

variable (h : Avoiding 3 (19 - 1) A)
include h

theorem Yi_one {u w : Fin 45} (hw : Yi A u w = 1) : w ≠ u ∧ A u w = 0 := by
  unfold Yi at hw
  by_cases e : w = u
  · subst e; rw [h.loopless] at hw; simp at hw
  · rw [ite_eq_right e] at hw; exact ⟨e, by linarith⟩

set_option maxHeartbeats 1000000 in
/-- **Step 4.** No red edge has exactly one page. -/
theorem no_one_page {x y : Fin 45} (hxy : A x y = 1) (c1 : common A x y = 1) : False := by
  have hreg := reg19 h
  obtain ⟨u, hu⟩ := some_page h (by omega : (1 : ℤ) ≤ common A x y)
  obtain ⟨cxu, cyu⟩ := one_page h hreg (by norm_num) (by norm_num) hxy c1 hu
  have hu2 := (mem_pages h).mp hu
  have hux : A u x = 1 := sy h hu2.1
  have huy : A u y = 1 := sy h hu2.2
  have cux : common A u x = 1 := by rw [common_comm h]; exact cxu
  have cuy : common A u y = 1 := by rw [common_comm h]; exact cyu
  have xy : x ≠ y := ne_of_adj h hxy
  have only : ∀ {a b : Fin 45}, A u a = 1 → A u b = 1 → A a b = 1 → common A u a = 1 →
      ∀ m, A u m = 1 → A a m = 1 → m = b := by
    intro a b hua hub hab ca m hum ham
    have hc : (pages A u a).card = 1 := by have := card_pages h u a; rw [ca] at this; exact_mod_cast this
    obtain ⟨c, hc⟩ := card_eq_one.mp hc
    have hb : b ∈ pages A u a := (mem_pages h).mpr ⟨hub, hab⟩
    have hm : m ∈ pages A u a := (mem_pages h).mpr ⟨hum, ham⟩
    rw [hc, mem_singleton] at hb hm; rw [hm, hb]
  have nbx := only hux huy hxy cux
  have nby := only huy hux (sy h hxy) cuy
  set Nu := univ.filter (fun m => A u m = 1) with hNu
  set K := (Nu.erase x).erase y with hK
  have memK : ∀ v, v ∈ K ↔ A u v = 1 ∧ v ≠ x ∧ v ≠ y := by
    intro v; simp only [hK, hNu, mem_erase, mem_filter, mem_univ, true_and]; tauto
  have cardN : Nu.card = 16 := by
    have := reg19 h u
    unfold deg at this
    have e : ∑ m, A u m = (Nu.card : ℤ) := by
      rw [card_filter]; push_cast; apply sum_congr rfl; intro m _
      rcases h.binary u m with e | e <;> simp [e]
    rw [e] at this; exact_mod_cast this
  have xN : x ∈ Nu := by simp [hNu, hux]
  have yN : y ∈ Nu.erase x := by simp [hNu, huy, Ne.symm xy]
  have cardK : K.card = 14 := by
    rw [hK, card_erase_of_mem yN, card_erase_of_mem xN, cardN]
  have hKu : ∀ v ∈ K, A u v = 1 := fun v hv => ((memK v).mp hv).1
  -- the budget makes `K` cubic
  have hcub : ∀ v ∈ K, common A u v = 3 := by
    intro v hv
    obtain ⟨huv, vx, vy⟩ := (memK v).mp hv
    have b := budget h u
    have sub := sum_le_sum_of_subset_of_nonneg (subset_univ ({x, y, v} : Finset (Fin 45)))
      (fun m _ _ => budget_nn h u m)
    rw [sum_insert (by simp [xy, Ne.symm vx]), sum_insert (by simp [Ne.symm vy]), sum_singleton, hux, huy, huv,
      cux, cuy] at sub
    have := red3 h huv
    linarith
  have hcl : ∀ v ∈ K, ∀ m, A u m = 1 → A v m = 1 → m ∈ K := by
    intro v hv m hum hvm
    obtain ⟨huv, vx, vy⟩ := (memK v).mp hv
    refine (memK m).mpr ⟨hum, ?_, ?_⟩
    · rintro rfl; exact vy (nbx v huv (sy h hvm))
    · rintro rfl; exact vx (nby v huv (sy h hvm))
  -- masks contain `x` or `y`
  have M1 : ∀ w, Yi A u w = 1 → A w x = 1 ∨ A w y = 1 := by
    have tot : ∑ w, Yi A u w * ((1 - A w x) * (1 - A w y)) = - cH A u x y := by
      have : ∀ w, Yi A u w * ((1 - A w x) * (1 - A w y)) =
          Yi A u w - Yi A u w * A w x - Yi A u w * A w y + Yi A u w * (A w x * A w y) := fun w => by ring
      rw [sum_congr rfl (fun w _ => this w), sum_add_distrib, sum_sub_distrib, sum_sub_distrib, sum_Yi h u,
        zY h hux, zY h huy, cY h hux huy, cux, cuy, c1]
      ring
    have nn : ∀ w, 0 ≤ Yi A u w * ((1 - A w x) * (1 - A w y)) := by
      intro w
      apply mul_nonneg (Yi_nn h u w)
      rcases h.binary w x with e | e <;> rcases h.binary w y with e' | e' <;> rw [e, e'] <;> norm_num
    have z : ∑ w, Yi A u w * ((1 - A w x) * (1 - A w y)) = 0 := by
      have := cH_nn h u x y; have := sum_nonneg (fun w (_ : w ∈ univ) => nn w); linarith
    intro w hw
    have := (sum_eq_zero_iff_of_nonneg (fun w _ => nn w)).mp z w (mem_univ w)
    rw [hw, one_mul] at this
    rcases mul_eq_zero.mp this with e | e
    · left; linarith
    · right; linarith
  -- every mask sees exactly six vertices of `K`
  have Nsplit : ∀ f : Fin 45 → ℤ, ∑ m, A u m * f m = f x + f y + ∑ m ∈ K, f m := by
    intro f
    rw [← sum_subset (subset_univ Nu)]
    · have e : Nu = insert x (insert y K) := by
        rw [hK, insert_erase yN, insert_erase xN]
      rw [e, sum_insert (by simp [memK, xy]), sum_insert (by simp [memK]), hux, huy,
        sum_congr rfl (fun m hm => by rw [hKu m hm])]
      simp only [one_mul]; ring
    · intro m _ hm
      have : A u m = 0 := by
        rcases h.binary u m with e | e
        · exact e
        · exact absurd (by simp [hNu, e]) hm
      rw [this]; ring
  have M6le : ∀ w, Yi A u w = 1 → ∑ v ∈ K, A w v ≤ 6 := by
    intro w hw
    obtain ⟨wu, uw⟩ := Yi_one h hw
    have b7 := blue7 h (Ne.symm wu) uw
    have e := Nsplit (A w)
    rw [common_eq h] at b7
    have : ∑ m, A u m * A w m * 1 = ∑ m, A u m * A w m := sum_congr rfl (fun m _ => by ring)
    rw [this, e] at b7
    rcases M1 w hw with e1 | e1
    · have := Ann h w y; linarith
    · have := Ann h w x; linarith
  have M6 : ∀ w, Yi A u w = 1 → ∑ v ∈ K, A w v = 6 := by
    have tot : ∑ w, Yi A u w * (6 - ∑ v ∈ K, A w v) = 0 := by
      have : ∑ w, Yi A u w * ∑ v ∈ K, A w v = ∑ v ∈ K, (15 - common A u v) := by
        simp only [mul_sum]; rw [sum_comm]
        exact sum_congr rfl (fun v hv => zY h (hKu v hv))
      rw [sum_congr rfl (fun w _ => by ring : ∀ w ∈ univ, Yi A u w * (6 - ∑ v ∈ K, A w v) =
        6 * Yi A u w - Yi A u w * ∑ v ∈ K, A w v), sum_sub_distrib, ← mul_sum, sum_Yi h u, this,
        sum_congr rfl (fun v hv => by rw [hcub v hv]), sum_const, cardK]
      norm_num
    have nn : ∀ w, 0 ≤ Yi A u w * (6 - ∑ v ∈ K, A w v) := by
      intro w
      rcases Yi_cases h u w with e | e
      · rw [e]; ring_nf; rfl
      · rw [e]; linarith [M6le w e]
    intro w hw
    have := (sum_eq_zero_iff_of_nonneg (fun w _ => nn w)).mp tot w (mem_univ w)
    rw [hw] at this; linarith
  -- the mask–edge incidences
  set E : Fin 45 → ℤ := fun w => ∑ a ∈ K, ∑ b ∈ K, A a b * (A w a * A w b) with hE
  have E1 : ∑ w, Yi A u w * E w = 84 := by
    have : ∑ w, Yi A u w * E w = ∑ a ∈ K, ∑ b ∈ K, A a b * ∑ w, Yi A u w * (A w a * A w b) := by
      simp only [hE, mul_sum]
      rw [sum_comm]; apply sum_congr rfl; intro a _
      rw [sum_comm]; apply sum_congr rfl; intro b _
      apply sum_congr rfl; intro w _; ring
    rw [this]
    have pt : ∀ a ∈ K, ∀ b ∈ K, A a b * ∑ w, Yi A u w * (A w a * A w b) = 2 * A a b := by
      intro a ha b hb
      rw [cY h (hKu a ha) (hKu b hb)]
      rcases h.binary a b with e | e
      · rw [e]; ring
      · have t := tight h hKu hcub hcl cardK ha hb e
        have z : cH A u a b = 0 := by
          apply sum_eq_zero; intro m _
          rcases h.binary u m with e1 | e1
          · rw [e1]; ring
          · rcases h.binary a m with e2 | e2
            · rw [e2]; ring
            · rcases h.binary b m with e3 | e3
              · rw [e3]; ring
              · exact (tri h (hKu a ha) (hKu b hb) e1 e e3 (sy h e2)).elim
        rw [e, t, z]; ring
    rw [sum_congr rfl (fun a ha => sum_congr rfl (fun b hb => pt a ha b hb))]
    have row : ∀ a ∈ K, ∑ b ∈ K, 2 * A a b = 6 := by
      intro a ha
      have := inner_K h hKu hcl ha (fun _ => 1)
      simp only [mul_one] at this
      rw [← mul_sum, this]
      have c := hcub a ha
      rw [common_eq h] at c
      simp only [mul_one] at c
      rw [c]; norm_num
    rw [sum_congr rfl row, sum_const, cardK]; norm_num
  have E2 : ∀ w, Yi A u w = 1 → E w ≤ 2 := by
    intro w hw
    by_contra hgt
    push Not at hgt
    obtain ⟨a, ha, b, hb, hab, hwa, hwb⟩ : ∃ a ∈ K, ∃ b ∈ K, A a b = 1 ∧ A w a = 1 ∧ A w b = 1 := by
      by_contra hno
      push Not at hno
      have : E w = 0 := by
        simp only [hE]
        apply sum_eq_zero; intro a ha; apply sum_eq_zero; intro b hb
        rcases h.binary a b with e | e
        · rw [e]; ring
        · rcases h.binary w a with e1 | e1
          · rw [e1]; ring
          · rcases h.binary w b with e2 | e2
            · rw [e2]; ring
            · exact absurd e2 (hno a ha b hb e e1)
      linarith
    obtain ⟨D, hDx, hDy, hT⟩ := mkDTK h hKu hcub hcl cardK ha hb hab
    have := mask_le h D hT hKu hcub hcl hw (M6 w hw) (hDx ▸ hwa) (hDy ▸ hwb)
    simp only [hE] at hgt
    linarith
  have : ∑ w, Yi A u w * E w ≤ ∑ w, Yi A u w * 2 := by
    apply sum_le_sum; intro w _
    rcases Yi_cases h u w with e | e
    · rw [e]; ring_nf; rfl
    · rw [e]; linarith [E2 w e]
  rw [← sum_mul, sum_Yi h u] at this
  linarith

end

end LeapsInBounds.Proofs.BookRamseyRow4.C19
