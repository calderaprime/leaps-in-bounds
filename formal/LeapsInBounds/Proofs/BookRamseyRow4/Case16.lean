module

public import LeapsInBounds.Proofs.BookRamseyRow4.Tree15
public import LeapsInBounds.Proofs.BookRamseyRow4.Row4Cycles

@[expose] public section

/-!
# `(4, 20)@47`, `k = 17`: the 16 good vertices

The word `I` leaves a set `C` of 16 good local vertices, closed under local adjacency, so `C` is cubic. For a page
`w ∉ N[u]` let `t = |M_w ∩ C|`, and let `e`, `f` be twice the numbers of edges of `C` inside `M_w` and inside its
complement. Counting the edges at the vertices of `C` gives `6t − 48 = e − f`; the same-membership rule gives
`e ≤ t` and `f ≤ 16 − t`; the blue pair cap gives `t ≤ 8`; and `e`, `f` are even. Together `e ≤ 6t − 40`. Over the 29 pages
`Σ t = 16 · 13 = 208`, while every edge of `C` has exactly two exterior pages, so `Σ e = 2 · 48 = 96`; but
`Σ (6t − 40) = 6 · 208 − 40 · 29 = 88 < 96`.

-/

namespace LeapsInBounds.Proofs.BookRamseyRow4

open LeapsInBounds.Proofs.BookRamseyWeighted

/-- A sum of values in `{0, 1}` over a finite set, with at most one value 1, is at most 1. -/
theorem fsum_le_one {s : Finset (Fin 47)} (g : Fin 47 → ℤ) (h01 : ∀ i ∈ s, g i = 0 ∨ g i = 1)
    (hu : ∀ i ∈ s, ∀ j ∈ s, g i = 1 → g j = 1 → i = j) : ∑ i ∈ s, g i ≤ 1 := by
  by_cases hex : ∃ i ∈ s, g i = 1
  · obtain ⟨i, hi, gi⟩ := hex
    rw [← Finset.add_sum_erase s g hi, gi]
    have : ∑ j ∈ s.erase i, g j = 0 := Finset.sum_eq_zero fun j hj => by
      obtain ⟨hji, hjs⟩ := Finset.mem_erase.mp hj
      rcases h01 j hjs with e | e
      · exact e
      · exact absurd (hu j hjs i hi e gi) hji
    rw [this]; norm_num
  · push Not at hex
    have : ∑ j ∈ s, g j = 0 := Finset.sum_eq_zero fun j hj => by
      rcases h01 j hj with e | e
      · exact e
      · exact absurd e (hex j hj)
    rw [this]; norm_num

theorem fsum_univ (C : Finset (Fin 47)) (g : Fin 47 → ℤ) :
    ∑ v ∈ C, g v = ∑ v, if v ∈ C then g v else 0 := by
  rw [← Finset.sum_filter]; congr 1; ext v; simp

section K17

variable {A : Fin 47 → Fin 47 → ℤ} (h : Avoiding 3 (20 - 1) A) (u : Fin 47)
  (hmax : ∀ v, deg A v ≤ deg A u) (hk : deg A u = 17)
include h hmax hk

/-- **The bound at one page** `w ∉ N[u]`: twice the edges of `C` inside `M_w` are at most `6 |M_w ∩ C| − 40`. -/
theorem page16 (C : Finset (Fin 47)) (hC : C.card = 16) (hgood : ∀ x ∈ C, Good A u x)
    (deg3 : ∀ v ∈ C, ∑ v' ∈ C, A v v' = 3) (w : Fin 47) (hwu : w ≠ u) (huw : A u w = 0) :
    ∑ v ∈ C, ∑ v' ∈ C, A v v' * A v w * A v' w ≤ 6 * ∑ v ∈ C, A v w - 40 := by
  have b : ∀ v : Fin 47, A v w = 0 ∨ A v w = 1 := fun v => h.binary v w
  have bA : ∀ v v' : Fin 47, A v v' = 0 ∨ A v v' = 1 := fun v v' => h.binary v v'
  set t := ∑ v ∈ C, A v w with ht
  set e := ∑ v ∈ C, ∑ v' ∈ C, A v v' * A v w * A v' w with he
  set f := ∑ v ∈ C, ∑ v' ∈ C, A v v' * (1 - A v w) * (1 - A v' w) with hf
  -- edge counting at the vertices of `C`
  have S1 : ∑ v ∈ C, ∑ v' ∈ C, A v v' * A v w = 3 * t := by
    rw [ht, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [← Finset.sum_mul, deg3 v hv]
  have S2 : ∑ v ∈ C, ∑ v' ∈ C, A v v' * (1 - A v w) = 3 * (16 - t) := by
    have : ∑ v ∈ C, ∑ v' ∈ C, A v v' * (1 - A v w) = ∑ v ∈ C, 3 * (1 - A v w) :=
      Finset.sum_congr rfl fun v hv => by rw [← Finset.sum_mul, deg3 v hv]
    rw [this, ← Finset.mul_sum, Finset.sum_sub_distrib, ht]
    simp [hC]
  have D1 : ∑ v ∈ C, ∑ v' ∈ C, A v v' * A v w =
      e + ∑ v ∈ C, ∑ v' ∈ C, A v v' * A v w * (1 - A v' w) := by
    rw [he, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v' _ => by ring
  have D2 : ∑ v ∈ C, ∑ v' ∈ C, A v v' * (1 - A v w) =
      f + ∑ v ∈ C, ∑ v' ∈ C, A v v' * (1 - A v w) * A v' w := by
    rw [hf, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v' _ => by ring
  have X : ∑ v ∈ C, ∑ v' ∈ C, A v v' * A v w * (1 - A v' w) =
      ∑ v ∈ C, ∑ v' ∈ C, A v v' * (1 - A v w) * A v' w := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun v' _ => by rw [h.symm v' v]; ring
  -- the same-membership rule
  have He : e ≤ t := by
    rw [he, ht]
    refine Finset.sum_le_sum fun v hv => ?_
    have hin : ∑ v' ∈ C, A v v' * A v w * A v' w = A v w * ∑ v' ∈ C, A v v' * A v' w := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v' _ => by ring
    rw [hin]
    rcases b v with e0 | e1
    · rw [e0]; simp
    · rw [e1, one_mul]
      apply fsum_le_one
      · intro i _; rcases bA v i with a | a <;> rcases b i with c | c <;> simp [a, c]
      · intro i hi j hj gi gj
        by_contra hij
        have ai : A v i = 1 := by rcases bA v i with a | a <;> rcases b i with c | c <;> simp_all
        have aj : A v j = 1 := by rcases bA v j with a | a <;> rcases b j with c | c <;> simp_all
        have wi : A i w = 1 := by rcases bA v i with a | a <;> rcases b i with c | c <;> simp_all
        have wj : A j w = 1 := by rcases bA v j with a | a <;> rcases b j with c | c <;> simp_all
        rcases same_in h u hmax hk (hgood v hv) (hgood i hi).1 (hgood j hj).1 ai aj hij hwu huw e1 with c | c
        · rw [wi] at c; norm_num at c
        · rw [wj] at c; norm_num at c
  have Hf : f ≤ 16 - t := by
    have : (16 : ℤ) - t = ∑ v ∈ C, (1 - A v w) := by rw [Finset.sum_sub_distrib, ht]; simp [hC]
    rw [this, hf]
    refine Finset.sum_le_sum fun v hv => ?_
    have hin : ∑ v' ∈ C, A v v' * (1 - A v w) * (1 - A v' w) =
        (1 - A v w) * ∑ v' ∈ C, A v v' * (1 - A v' w) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v' _ => by ring
    rw [hin]
    rcases b v with e0 | e1
    · rw [e0, sub_zero, one_mul]
      apply fsum_le_one
      · intro i _; rcases bA v i with a | a <;> rcases b i with c | c <;> simp [a, c]
      · intro i hi j hj gi gj
        by_contra hij
        have ai : A v i = 1 := by rcases bA v i with a | a <;> rcases b i with c | c <;> simp_all
        have aj : A v j = 1 := by rcases bA v j with a | a <;> rcases b j with c | c <;> simp_all
        have wi : A i w = 0 := by rcases bA v i with a | a <;> rcases b i with c | c <;> simp_all
        have wj : A j w = 0 := by rcases bA v j with a | a <;> rcases b j with c | c <;> simp_all
        rcases same_out h u hmax hk (hgood v hv) (hgood i hi).1 (hgood j hj).1 ai aj hij huw e0 with c | c
        · rw [wi] at c; norm_num at c
        · rw [wj] at c; norm_num at c
    · rw [e1]; simp
  -- the blue pair cap: at most 8 vertices of `H` in a mask
  have Ht : t ≤ 8 := by
    have hb := h.blue_cap u w (Ne.symm hwu) huw
    rw [blue_common_on_pair h u w (Ne.symm hwu), huw] at hb
    have hc : t ≤ common A u w := by
      rw [ht]
      unfold common
      calc ∑ v ∈ C, A v w = ∑ v ∈ C, A u v * A v w :=
            Finset.sum_congr rfl fun v hv => by rw [(hgood v hv).1, one_mul]
        _ ≤ ∑ v, A u v * A v w := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun v _ _ => by rcases bA u v with a | a <;> rcases b v with c | c <;> simp [a, c]
    have := hmax w
    push_cast at hb
    linarith
  -- evenness: `e` and `f` count ordered pairs
  have Ee : Even e := by
    have : e = ∑ v, ∑ v', (if v ∈ C then (if v' ∈ C then A v v' * A v w * A v' w else 0) else 0) := by
      rw [he, fsum_univ]
      exact Finset.sum_congr rfl fun v _ => by split_ifs <;> [rw [fsum_univ]; simp]
    rw [this]
    apply even_sym_sum
    · intro x y; by_cases hx : x ∈ C <;> by_cases hy : y ∈ C <;> simp [hx, hy, h.symm x y]; ring
    · intro x; simp [h.loopless]
  have Ef : Even f := by
    have : f = ∑ v, ∑ v', (if v ∈ C then (if v' ∈ C then A v v' * (1 - A v w) * (1 - A v' w) else 0) else 0) := by
      rw [hf, fsum_univ]
      exact Finset.sum_congr rfl fun v _ => by split_ifs <;> [rw [fsum_univ]; simp]
    rw [this]
    apply even_sym_sum
    · intro x y; by_cases hx : x ∈ C <;> by_cases hy : y ∈ C <;> simp [hx, hy, h.symm x y]; ring
    · intro x; simp [h.loopless]
  have e0 : 0 ≤ e := Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun v' _ => by
    rcases bA v v' with a | a <;> rcases b v with c | c <;> rcases b v' with d | d <;> simp [a, c, d]
  have f0 : 0 ≤ f := Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun v' _ => by
    rcases bA v v' with a | a <;> rcases b v with c | c <;> rcases b v' with d | d <;> simp [a, c, d]
  obtain ⟨p, hp⟩ := Ee
  obtain ⟨r, hr⟩ := Ef
  omega

/-- **The 16 good vertices are impossible**. -/
theorem comp16_false (C : Finset (Fin 47)) (hC : C.card = 16) (hG : GoodComp A u C) : False := by
  obtain ⟨hgood, hcl⟩ := hG
  have s : ∀ {a b : Fin 47}, A a b = 1 → A b a = 1 := fun hab => by rw [h.symm]; exact hab
  have bA : ∀ v v' : Fin 47, A v v' = 0 ∨ A v v' = 1 := fun v v' => h.binary v v'
  -- `C` is cubic
  have deg3 : ∀ v ∈ C, ∑ v' ∈ C, A v v' = 3 := by
    intro v hv
    have hq := (hgood v hv).2.1
    unfold common at hq
    rw [← hq, fsum_univ]
    refine Finset.sum_congr rfl fun v' _ => ?_
    by_cases hv' : v' ∈ C
    · rw [ite_eq_left hv', (hgood v' hv').1, one_mul, h.symm v' v]
    · rw [ite_eq_right hv']
      rcases bA u v' with a | a
      · rw [a, zero_mul]
      · rcases bA v v' with c | c
        · rw [h.symm v' v, c, mul_zero]
        · exact absurd (hcl v hv v' a c) hv'
  -- every edge of `C` has exactly two exterior pages
  have pages : ∀ v ∈ C, ∀ v' ∈ C, A v v' * ∑ w, Iu A u w * A v w * A v' w = 2 * A v v' := by
    intro v hv v' hv'
    rcases bA v v' with a | a
    · rw [a]; simp
    · rw [a, ycnt_eq h u v v']
      have gv := hgood v hv
      obtain ⟨z, hzy, huz, hzx⟩ := other_page h (hgood v' hv').1 (s a) (by have := gv.2.1; omega)
      have hyz := pages_blue h u (no_local_triangle h u hmax hk) gv.1 (hgood v' hv').1 huz a (s hzx)
      obtain ⟨-, -, c1, -⟩ := tight_pair h gv.1 (hgood v' hv').1 huz a (s hzx) hyz (Ne.symm hzy)
        (by rw [← common_eq_cX h]; exact gv.2.1) (by rw [gv.2.2, hk]; norm_num)
      have hE : eS A u v v' = 0 := by
        unfold eS
        refine Finset.sum_eq_zero fun x _ => ?_
        rcases bA u x with p | p
        · rw [p]; simp
        · rcases bA v x with q | q
          · rw [q]; simp
          · rcases bA v' x with r | r
            · rw [r]; simp
            · exact (tri_false h u hmax hk gv.1 (hgood v' hv').1 p a r q).elim
      rw [c1, s gv.1, s (hgood v' hv').1, hE]; norm_num
  -- the sums over the pages outside `N[u]`
  have Iu01 : ∀ w, Iu A u w = 0 ∨ (Iu A u w = 1 ∧ w ≠ u ∧ A u w = 0) := by
    intro w
    by_cases hw : w = u
    · left; simp [Iu, hw]
    · rcases bA u w with e | e
      · right; exact ⟨by simp [Iu, hw, e], hw, e⟩
      · left; simp [Iu, hw, e]
  have bound : ∀ w, Iu A u w * (∑ v ∈ C, ∑ v' ∈ C, A v v' * A v w * A v' w) ≤
      Iu A u w * (6 * ∑ v ∈ C, A v w - 40) := by
    intro w
    rcases Iu01 w with e | ⟨e, hw, huw⟩
    · rw [e]; simp
    · rw [e, one_mul, one_mul]
      exact page16 h u hmax hk C hC hgood deg3 w hw huw
  have hsum := Finset.sum_le_sum (fun w (_ : w ∈ Finset.univ) => bound w)
  have T : ∑ w, Iu A u w * ∑ v ∈ C, A v w = 208 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ v ∈ C, ∑ w, Iu A u w * A v w = 13 := by
      intro v hv
      rw [sumIA h u v, (hgood v hv).2.2, hk, s (hgood v hv).1, ← common_eq_cX h, (hgood v hv).2.1]; norm_num
    rw [Finset.sum_congr rfl this]
    simp [hC]
  have E : ∑ w, Iu A u w * (∑ v ∈ C, ∑ v' ∈ C, A v v' * A v w * A v' w) = 96 := by
    have : ∀ w, Iu A u w * (∑ v ∈ C, ∑ v' ∈ C, A v v' * A v w * A v' w) =
        ∑ v ∈ C, ∑ v' ∈ C, A v v' * (Iu A u w * A v w * A v' w) := fun w => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v' _ => by ring
    rw [Finset.sum_congr rfl fun w _ => this w, Finset.sum_comm]
    have : ∀ v ∈ C, ∑ w, ∑ v' ∈ C, A v v' * (Iu A u w * A v w * A v' w) = 6 := by
      intro v hv
      rw [Finset.sum_comm]
      have : ∀ v' ∈ C, ∑ w, A v v' * (Iu A u w * A v w * A v' w) = 2 * A v v' := fun v' hv' => by
        rw [← Finset.mul_sum]; exact pages v hv v' hv'
      rw [Finset.sum_congr rfl this, ← Finset.mul_sum, deg3 v hv]; norm_num
    rw [Finset.sum_congr rfl this]
    simp [hC]
  have Y : ∑ w, Iu A u w = 29 := by rw [sumI h u, hk]; norm_num
  have R : ∑ w, Iu A u w * (6 * ∑ v ∈ C, A v w - 40) = 6 * 208 - 40 * 29 := by
    have : ∀ w, Iu A u w * (6 * ∑ v ∈ C, A v w - 40) = 6 * (Iu A u w * ∑ v ∈ C, A v w) - 40 * Iu A u w :=
      fun w => by ring
    rw [Finset.sum_congr rfl fun w _ => this w, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, T, Y]
  rw [E, R] at hsum
  norm_num at hsum

end K17

end LeapsInBounds.Proofs.BookRamseyRow4
