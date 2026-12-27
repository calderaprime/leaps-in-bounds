module
public import LeapsInBounds.Proofs.BookRamseyClasses.Graph
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
@[expose] public section
open Finset Matrix LeapsInBounds.BookRamsey
namespace LeapsInBounds.Proofs.BookRamsey713
open LeapsInBounds.Proofs.BookRamseyClasses
theorem trace_idempotent {N : ℕ} (E : Matrix (Fin N) (Fin N) ℝ) (h : E * E = E) :
    ∃ r : ℕ, E.trace = r := by
  have hf : IsIdempotentElem (Matrix.toLin' E) := by
    show Matrix.toLin' E * Matrix.toLin' E = Matrix.toLin' E
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, h]
  have := (LinearMap.IsIdempotentElem.isProj_range _ hf).trace
  exact ⟨Module.finrank ℝ (LinearMap.range (Matrix.toLin' E)), by
    rw [← Matrix.trace_toLin'_eq]; exact this⟩
theorem no_trace {N : ℕ} (hN : 0 < N) (M : Matrix (Fin N) (Fin N) ℝ) (κ μ θ t : ℚ)
    (J : Matrix (Fin N) (Fin N) ℝ) (hJ : J = Matrix.of fun _ _ => (1 : ℝ))
    (sq : M * M = (κ : ℝ) • 1 + (μ : ℝ) • J) (mj : M * J = (θ : ℝ) • J)
    (jm : J * M = (θ : ℝ) • J) (tr : M.trace = (t : ℝ)) (std : θ ^ 2 = κ + μ * N)
    (κpos : 0 < κ) (ne : t ≠ θ) (irr : Irrational (Real.sqrt κ)) : False := by
  have N0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have jj : J * J = (N : ℝ) • J := by
    subst hJ
    ext i j
    simp [Matrix.mul_apply]
  have std' : (θ : ℝ) ^ 2 = κ + μ * N := by exact_mod_cast std
  have κR : (0 : ℝ) < κ := by exact_mod_cast κpos
  set r : ℝ := Real.sqrt κ with hr
  have rpos : 0 < r := Real.sqrt_pos.mpr κR
  have r2 : r * r = κ := Real.mul_self_sqrt κR.le
  set P : Matrix (Fin N) (Fin N) ℝ := M - ((θ : ℝ) / N) • J with hP
  set Q : Matrix (Fin N) (Fin N) ℝ := 1 - (1 / (N : ℝ)) • J with hQ
  have pj : P * J = 0 := by
    rw [hP, Matrix.sub_mul, mj, Matrix.smul_mul, jj, smul_smul, div_mul_cancel₀ _ N0, sub_self]
  have jp : J * P = 0 := by
    rw [hP, Matrix.mul_sub, jm, Matrix.mul_smul, jj, smul_smul, div_mul_cancel₀ _ N0, sub_self]
  have pq : P * Q = P := by
    rw [hQ, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, pj, smul_zero, sub_zero]
  have qp : Q * P = P := by
    rw [hQ, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, jp, smul_zero, sub_zero]
  have qq : Q * Q = Q := by
    have qj : Q * J = 0 := by
      rw [hQ, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, jj, smul_smul,
        one_div_mul_cancel N0, one_smul, sub_self]
    conv_lhs => arg 2; rw [hQ]
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, qj, smul_zero, sub_zero]
  have pp : P * P = (κ : ℝ) • Q := by
    have e : P * P = M * P := by
      conv_lhs => arg 1; rw [hP]
      rw [Matrix.sub_mul, Matrix.smul_mul, jp, smul_zero, sub_zero]
    have c : (μ : ℝ) - (θ : ℝ) / N * θ = -((κ : ℝ) * (1 / N)) := by
      field_simp
      linear_combination -std'
    rw [e, hP, Matrix.mul_sub, sq, Matrix.mul_smul, mj, smul_smul, add_sub_assoc, ← sub_smul, c,
      hQ, smul_sub, smul_smul, neg_smul, ← sub_eq_add_neg]
  set E : Matrix (Fin N) (Fin N) ℝ := (1 / 2 : ℝ) • (Q + r⁻¹ • P) with hE
  have idem : E * E = E := by
    have s : (Q + r⁻¹ • P) * (Q + r⁻¹ • P) = (2 : ℝ) • (Q + r⁻¹ • P) := by
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, qq, Matrix.mul_smul, qp,
        Matrix.smul_mul, pq, Matrix.smul_mul, Matrix.mul_smul, pp, smul_smul, smul_smul]
      have k1 : r⁻¹ * r⁻¹ * (κ : ℝ) = 1 := by
        rw [← r2]
        field_simp
      rw [k1, one_smul, two_smul]
      abel
    rw [hE, Matrix.smul_mul, Matrix.mul_smul, s, smul_smul, smul_smul]
    norm_num
  obtain ⟨n, hn⟩ := trace_idempotent E idem
  have tj : J.trace = (N : ℝ) := by
    subst hJ
    simp [Matrix.trace]
  have tq : Q.trace = (N : ℝ) - 1 := by
    rw [hQ, trace_sub, trace_one, trace_smul, tj, Fintype.card_fin, smul_eq_mul,
      one_div_mul_cancel N0]
  have tp : P.trace = (t : ℝ) - θ := by
    rw [hP, trace_sub, trace_smul, tj, tr, smul_eq_mul, div_mul_cancel₀ _ N0]
  rw [hE, trace_smul, trace_add, trace_smul, tq, tp, smul_eq_mul, smul_eq_mul] at hn
  have key : ((t : ℝ) - θ) = ((2 * (n : ℤ) - N + 1 : ℤ) : ℝ) * r := by
    have : r⁻¹ * ((t : ℝ) - θ) = 2 * (n : ℝ) - N + 1 := by linarith
    have h2 : r * (r⁻¹ * ((t : ℝ) - θ)) = (t : ℝ) - θ := by
      rw [← mul_assoc, mul_inv_cancel₀ rpos.ne', one_mul]
    rw [this] at h2
    push_cast
    rw [← h2]
    ring
  set z : ℤ := 2 * (n : ℤ) - N + 1 with hz
  have z0 : z ≠ 0 := by
    intro c
    rw [c, Int.cast_zero, zero_mul, sub_eq_zero] at key
    exact ne (by exact_mod_cast key)
  have rq : r = (((t - θ) / z : ℚ) : ℝ) := by
    have zR : (z : ℝ) ≠ 0 := by exact_mod_cast z0
    push_cast
    rw [key]
    field_simp
  exact irr ⟨_, rq.symm⟩
theorem no_regular {N n k l u : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hr : ¬ HasBook G (l + 1)) (hb : ¬ HasBook Gᶜ n) (reg : ∀ x, G.degree x = k)
    (hN : 0 < N) (hu : u + N = n + 1 + 2 * k)
    (count : k * l + (N - 1 - k) * u + k = k * k) (hk : k + 1 ≤ N)
    (s κ : ℚ) (hs : s = ((u : ℚ) - l) / 2) (hκ : κ = (k : ℚ) - u + s ^ 2)
    (std : ((k : ℚ) + s) ^ 2 = κ + u * N) (κpos : 0 < κ) (ne : (N : ℚ) * s ≠ k + s)
    (irr : Irrational (Real.sqrt κ)) : False := by
  classical
  let C : Fin N → Fin N → Finset (Fin N) := fun x y => univ.filter fun z => G.Adj x z ∧ G.Adj y z
  have deg : ∀ x, (univ.filter fun z => G.Adj x z).card = k := fun x => by
    rw [← degree_eq]; exact reg x
  have self : ∀ x, (C x x).card = k := fun x => by
    have : C x x = univ.filter fun z => G.Adj x z := by
      ext z; simp [C]
    rw [this, deg]
  have adjle : ∀ x y, G.Adj x y → (C x y).card ≤ l := fun x y h =>
    Nat.lt_succ_iff.mp (pages_lt G hr h)
  have nadjle : ∀ x y, x ≠ y → ¬ G.Adj x y → (C x y).card ≤ u := by
    intro x y ne' h
    have c : Gᶜ.Adj x y := ⟨ne', h⟩
    have p := pages_lt Gᶜ hb c
    have e : (univ.filter fun w => Gᶜ.Adj x w ∧ Gᶜ.Adj y w)
        = univ \ ({x, y} ∪ ((univ.filter fun z => G.Adj x z)
          ∪ (univ.filter fun z => G.Adj y z))) := by
      ext w
      simp only [SimpleGraph.compl_adj, mem_filter, mem_univ, true_and, mem_sdiff, mem_union,
        mem_insert, mem_singleton, not_or]
      constructor
      · rintro ⟨⟨a, b⟩, ⟨c', d⟩⟩
        exact ⟨⟨Ne.symm a, Ne.symm c'⟩, b, d⟩
      · rintro ⟨⟨a, c'⟩, b, d⟩
        exact ⟨⟨Ne.symm a, b⟩, ⟨Ne.symm c', d⟩⟩
    have both := card_union_add_card_inter (univ.filter fun z => G.Adj x z)
      (univ.filter fun z => G.Adj y z)
    have inter : (univ.filter fun z => G.Adj x z) ∩ (univ.filter fun z => G.Adj y z) = C x y := by
      ext z; simp [C]
    rw [inter, deg, deg] at both
    have dis : Disjoint ({x, y} : Finset (Fin N))
        ((univ.filter fun z => G.Adj x z) ∪ (univ.filter fun z => G.Adj y z)) := by
      rw [disjoint_left]
      intro w hw hw'
      simp only [mem_insert, mem_singleton, mem_union, mem_filter, mem_univ, true_and] at hw hw'
      rcases hw with rfl | rfl
      · rcases hw' with h' | h'
        · exact G.irrefl h'
        · exact h h'.symm
      · rcases hw' with h' | h'
        · exact h h'
        · exact G.irrefl h'
    have le := card_le_univ (({x, y} : Finset (Fin N))
      ∪ ((univ.filter fun z => G.Adj x z) ∪ (univ.filter fun z => G.Adj y z)))
    rw [e, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      card_union_of_disjoint dis, card_pair ne'] at p
    rw [card_union_of_disjoint dis, card_pair ne', Fintype.card_fin] at le
    omega
  have paths : ∀ x, ∑ y, (C x y).card = k * k := by
    intro x
    have e : ∀ y, (C x y).card = ∑ z ∈ univ.filter (fun z => G.Adj x z), if G.Adj y z then 1 else 0 := by
      intro y
      rw [← card_filter, filter_filter]
    rw [sum_congr rfl fun y _ => e y, sum_comm]
    have one : ∀ z, (∑ y, if G.Adj y z then 1 else 0) = k := by
      intro z
      rw [← card_filter]
      have : (univ.filter fun y => G.Adj y z) = univ.filter fun y => G.Adj z y :=
        filter_congr fun y _ => G.adj_comm y z
      rw [this, deg]
    rw [sum_congr rfl fun z _ => one z, sum_const, deg, smul_eq_mul]
  have exact' : ∀ x y, x ≠ y → (C x y).card = if G.Adj x y then l else u := by
    intro x y hxy
    let bound : Fin N → ℕ := fun y => if y = x then k else if G.Adj x y then l else u
    have le : ∀ y ∈ (univ : Finset (Fin N)), (C x y).card ≤ bound y := by
      intro y _
      dsimp only [bound]
      split
      · next h => rw [h, self]
      · next h =>
        split
        · next a => exact adjle x y a
        · next a => exact nadjle x y (Ne.symm h) a
    have total : ∑ y, bound y = k * k := by
      rw [← add_sum_erase _ _ (mem_univ x)]
      have bx : bound x = k := by simp [bound]
      have rest : ∑ y ∈ univ.erase x, bound y = k * l + (N - 1 - k) * u := by
        have e : ∀ y ∈ univ.erase x, bound y = if G.Adj x y then l else u := by
          intro y hy
          simp only [bound, ite_eq_right (mem_erase.mp hy).1]
        rw [sum_congr rfl e, sum_ite, sum_const, sum_const, smul_eq_mul, smul_eq_mul]
        have a : (univ.erase x).filter (fun y => G.Adj x y) = univ.filter fun y => G.Adj x y := by
          ext y
          simp only [mem_filter, mem_erase, mem_univ, and_true, true_and, and_iff_right_iff_imp]
          exact fun h => h.ne'
        have b := card_filter_add_card_filter_not (s := univ.erase x) (fun y => G.Adj x y)
        rw [a, deg, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at b
        rw [a, deg, show ((univ.erase x).filter fun y => ¬ G.Adj x y).card = N - 1 - k by omega]
      rw [bx, rest]
      omega
    have all := (sum_eq_sum_iff_of_le le).mp (by rw [paths, total]) y (mem_univ y)
    rw [all]
    simp only [bound, ite_eq_right (Ne.symm hxy)]
  set J : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun _ _ => (1 : ℝ) with hJ
  set A : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun x y => if G.Adj x y then (1 : ℝ) else 0 with hA
  have rowsum : ∀ x, (∑ z, if G.Adj x z then (1 : ℝ) else 0) = k := fun x => by
    rw [sum_boole, deg]
  have aa : A * A = ((k : ℝ) - u) • 1 + ((l : ℝ) - u) • A + (u : ℝ) • J := by
    ext x y
    have e : (A * A) x y = ((C x y).card : ℝ) := by
      rw [Matrix.mul_apply]
      have : ∀ z, A x z * A z y = if G.Adj x z ∧ G.Adj y z then (1 : ℝ) else 0 := by
        intro z
        simp only [hA, of_apply, G.adj_comm z y]
        by_cases a : G.Adj x z <;> by_cases b : G.Adj y z <;> simp [a, b]
      rw [sum_congr rfl fun z _ => this z, sum_boole]
    rw [e]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hA, hJ, of_apply, Matrix.one_apply]
    by_cases h : x = y
    · subst h
      simp [self, G.irrefl]
    · rw [exact' x y h]
      by_cases a : G.Adj x y
      · simp [a, h]
      · simp [a, h]
  have aj : A * J = (k : ℝ) • J := by
    ext x y
    rw [Matrix.mul_apply]
    simp only [hA, hJ, of_apply, mul_one, Matrix.smul_apply, smul_eq_mul]
    exact rowsum x
  have ja : J * A = (k : ℝ) • J := by
    ext x y
    rw [Matrix.mul_apply]
    simp only [hA, hJ, of_apply, one_mul, Matrix.smul_apply, smul_eq_mul, mul_one]
    rw [← rowsum y]
    exact sum_congr rfl fun z _ => by simp only [G.adj_comm z y]
  set M : Matrix (Fin N) (Fin N) ℝ := A + (s : ℝ) • 1 with hM
  have sR : (s : ℝ) = ((u : ℝ) - l) / 2 := by rw [hs]; push_cast; ring
  have κR : (κ : ℝ) = (k : ℝ) - u + (s : ℝ) ^ 2 := by rw [hκ]; push_cast; ring
  have mm : M * M = (κ : ℝ) • 1 + ((u : ℚ) : ℝ) • J := by
    rw [hM, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, aa, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      smul_smul, κR, Rat.cast_natCast]
    have c : (l : ℝ) - u + s + s = 0 := by rw [sR]; ring
    have h0 : ((l : ℝ) - u) • A + (s : ℝ) • A + (s : ℝ) • A = 0 := by
      rw [← add_smul, ← add_smul, c, zero_smul]
    rw [add_smul ((k : ℝ) - u) ((s : ℝ) ^ 2), sq]
    linear_combination (norm := abel) h0
  have mj : M * J = (((k : ℚ) + s : ℚ) : ℝ) • J := by
    rw [hM, Matrix.add_mul, aj, Matrix.smul_mul, Matrix.one_mul, ← add_smul]
    push_cast
    rfl
  have jm : J * M = (((k : ℚ) + s : ℚ) : ℝ) • J := by
    rw [hM, Matrix.mul_add, ja, Matrix.mul_smul, Matrix.mul_one, ← add_smul]
    push_cast
    rfl
  have tr : M.trace = (((N : ℚ) * s : ℚ) : ℝ) := by
    have a : A.trace = 0 := by
      simp [Matrix.trace, hA, G.irrefl]
    rw [hM, trace_add, trace_smul, trace_one, a, zero_add, Fintype.card_fin, smul_eq_mul]
    push_cast
    ring
  exact no_trace hN M κ (u : ℚ) ((k : ℚ) + s) ((N : ℚ) * s) J hJ mm mj jm tr std κpos ne irr
theorem irr : Irrational (Real.sqrt ((45 / 4 : ℚ) : ℝ)) := by
  rw [irrational_sqrt_ratCast_iff_of_nonneg (by norm_num)]
  rintro ⟨r, hr⟩
  have h : IsSquare ((45 : ℕ) : ℚ) := ⟨2 * r, by push_cast; linear_combination 4 * hr⟩
  rw [Rat.isSquare_natCast_iff] at h
  obtain ⟨c, hc⟩ := h
  have : c < 7 := by nlinarith
  interval_cases c <;> omega
theorem regular18 (G : SimpleGraph (Fin 41)) [DecidableRel G.Adj] (hr : ¬ HasBook G 7)
    (hb : ¬ HasBook Gᶜ 13) (reg : ∀ x, G.degree x = 18) : False :=
  no_regular (l := 6) (u := 9) G hr hb reg (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (3 / 2 : ℚ) (45 / 4 : ℚ) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) irr
theorem regular19 (G : SimpleGraph (Fin 41)) [DecidableRel G.Adj] (reg : ∀ x, G.degree x = 19) :
    False := by
  have s := G.sum_degrees_eq_twice_card_edges
  rw [Finset.sum_congr rfl fun x _ => reg x, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at s
  omega
end LeapsInBounds.Proofs.BookRamsey713
