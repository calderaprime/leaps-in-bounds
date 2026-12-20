module

public import LeapsInBounds.Statements.DegreeDiameter
public import LeapsInBounds.Proofs.DegreeDiameterCubicReduce
public import LeapsInBounds.Proofs.CubicGirth
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic

/-!
# No cubic Moore graph of diameter `5 ≤ k ≤ 10`, by counting closed walks

In a cubic graph of diameter at most `K` on `M(3, K) = 3 · 2^K - 2` vertices, non-backtracking walks
of length at most `K` are determined by their ends (`Moore.gir`). A closed non-backtracking walk of
length `L = 2K + 1`, as a map `ZMod L → V`, is then determined by its first `K + 1` steps, and every
walk of length `K + 1` closes up (`Moore.close`), so there are `n · 3 · 2^K` of them. Turning them by
`m` steps, where `p · m = L` with `p` prime and `1 ≤ m ≤ K + 1`, has order `p` and no fixed point (it
would be a closed walk of length `m`), so `p ∣ n · 3 · 2^K` (`Moore.dvd`). For `5 ≤ K ≤ 10` it is
not, which with parity gives `N(3, k) ≤ M - 2` without Damerell's theorem (`upper_M2`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace LeapsInBounds.Proofs.CubicMoore

open SimpleGraph Finset LeapsInBounds.Proofs.CubicLayers LeapsInBounds.Proofs.CubicWalks
  LeapsInBounds.Proofs.CubicCycles LeapsInBounds.Proofs.CubicGirth

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A closed non-backtracking walk of length `n`. -/
structure NbC (G : SimpleGraph V) (n : ℕ) (c : ZMod n → V) : Prop where
  adj : ∀ i, G.Adj (c i) (c (i + 1))
  nb : ∀ i, c i ≠ c (i + 2)

namespace NbC

variable {n : ℕ} {c : ZMod n → V}

lemma arc_mem (hc : NbC G n c) (i : ZMod n) : ∀ k, arc c i k ∈ nbw G (c i) k
  | 0 => mem_nbw_zero.mpr rfl
  | k + 1 => by
    refine mem_nbw_succ.mpr ⟨_, _, rfl, hc.arc_mem i k, ?_, ?_⟩
    · rw [headD_arc]
      have := hc.adj (i + k)
      push_cast at this ⊢
      rwa [add_assoc] at this
    · rcases k with _ | k
      · simp [arc]
      · simp only [arc, List.tail_cons, head?_arc, ne_eq, Option.some.injEq]
        intro e
        exact hc.nb (i + (k : ℕ)) (by rw [← e]; congr 1; push_cast; ring)

lemma pos_arc (hc : NbC G n c) (i : ZMod n) {k m : ℕ} (hm : m ≤ k) :
    pos (c i) (arc c i k) m = c (i + m) := by
  obtain ⟨-, hph⟩ := prefix_mem_nbw (hc.arc_mem i k) hm
  rw [← hph]
  have key : ∀ d, (arc c i (m + d)).drop d = arc c i m := by
    intro d
    induction d with
    | zero => simp
    | succ d ih => rw [show m + (d + 1) = (m + d) + 1 by omega, arc, List.drop_succ_cons, ih]
  have := key (k - m)
  rw [show m + (k - m) = k by omega] at this
  rw [this, headD_arc]

lemma reflect (hc : NbC G n c) : NbC G n fun j => c (-j) where
  adj i := by
    have := hc.adj (-(i + 1))
    rw [show -(i + 1) + 1 = -i by ring] at this
    exact this.symm
  nb i := by
    have := hc.nb (-(i + 2))
    rw [show -(i + 2) + 2 = -i by ring] at this
    exact this.symm

lemma shift (hc : NbC G n c) (a : ZMod n) : NbC G n fun j => c (j + a) where
  adj i := by rw [show i + 1 + a = i + a + 1 by ring]; exact hc.adj (i + a)
  nb i := by rw [show i + 2 + a = i + a + 2 by ring]; exact hc.nb (i + a)

end NbC

/-- A cubic graph of diameter at most `K ≥ 3` with `M(3, K)` vertices. -/
structure Moore (G : SimpleGraph V) [DecidableRel G.Adj] (K : ℕ) : Prop where
  conn : G.Connected
  cubic : IsCubic G
  diam : ∀ x w, G.dist x w ≤ K
  card : (Fintype.card V : ℤ) = 3 * 2 ^ K - 2
  three_le : 3 ≤ K

namespace Moore

variable {K : ℕ} (h : Moore G K)
include h

/-- Walks of length at most `K` are determined by their ends. -/
theorem unique (x : V) {l₁ l₂ : List V} (h₁ : l₁ ∈ nbwLE G x K) (h₂ : l₂ ∈ nbwLE G x K)
    (he : l₁.headD x = l₂.headD x) : l₁ = l₂ := by
  by_contra hne
  have h2 : (2 : ℤ) ≤ mult (G := G) x K (l₁.headD x) := by
    exact_mod_cast two_le_mult h₁ h₂ hne rfl he.symm
  have := sum_mult_sub_one_le h.conn h.cubic x K (h.diam x) {l₁.headD x}
  rw [sum_singleton, h.card] at this
  linarith

theorem gir : Gir G (K + 1) :=
  ⟨h.conn, h.cubic, by have := h.three_le; omega,
    fun x _ _ h₁ h₂ he => h.unique x (by simpa using h₁) (by simpa using h₂) he⟩

/-- **Closing up.** A walk `w` of length `K + 1` from `v` and the walk `q` of length `K` from `v` to
its end form a closed non-backtracking walk: they arrive from different vertices and leave `v`
differently. -/
theorem close (v : V) {w : List V} (hw : w ∈ nbw G v (K + 1)) :
    ∃ q ∈ nbw G v K, q.headD v = w.headD v ∧ pos v q (K - 1) ≠ pos v w K ∧
      pos v q 1 ≠ pos v w 1 := by
  have hg := h.gir
  have hK := h.three_le
  have hjK := h.diam v (w.headD v)
  obtain ⟨q, hq, hqh, -⟩ := exists_nbw_of_dist h.conn v _ (w.headD v) rfl
  generalize G.dist v (w.headD v) = j at hq hjK
  have hqw : q ≠ w := fun e => by
    have := length_of_mem_nbw hq
    rw [e, length_of_mem_nbw hw] at this
    omega
  obtain ⟨hwK, hwKh⟩ := prefix_mem_nbw hw (show K ≤ K + 1 by omega)
  have hjK' : j = K := by
    by_contra hne
    rcases j with _ | j
    · rw [mem_nbw_zero.mp hq] at hqh
      exact hg.no_closed v hw (by omega) le_rfl (by simpa using hqh.symm)
    · have hp := hg.pred_ne v hq hw (by omega) le_rfl hqh hqw
      have ew := pred_prefix hw (show 1 ≤ K + 1 by omega) le_rfl
      simp only [Nat.sub_self, List.drop_zero, Nat.add_sub_cancel] at ew
      have hadj : G.Adj (q.headD v) (pos v w K) := by
        rw [hqh, ← pos_length hw]
        exact (adj_pos hw (show K < K + 1 by omega)).symm
      have hq' : pos v w K :: q ∈ nbw G v (j + 1 + 1) :=
        mem_nbw_succ.mpr ⟨_, _, rfl, hq, hadj, fun e => hp (e.symm.trans ew.symm)⟩
      have e := h.unique v (mem_nbwLE hq' (by omega)) (mem_nbwLE hwK le_rfl)
        (by rw [List.headD_cons, hwKh])
      have e1 := length_of_mem_nbw hq'
      rw [e, length_of_mem_nbw hwK] at e1
      obtain ⟨-, hw2h⟩ := prefix_mem_nbw hw (show K - 1 ≤ K + 1 by omega)
      have hq2 : q = w.drop 2 := by
        have := congrArg List.tail e
        rw [List.tail_cons, show K + 1 - K = 1 by omega, List.tail_drop] at this
        exact this
      have hpe : pos v w (K + 1) = pos v w (K - 1) := by
        rw [pos_length hw, ← hqh, hq2, ← hw2h, show K + 1 - (K - 1) = 2 by omega]
      have := hg.pos_inj v hw le_rfl le_rfl (by omega) hpe
      omega
  subst j
  refine ⟨q, hq, hqh, fun e => ?_, fun e => ?_⟩
  · obtain ⟨hq1, hq1h⟩ := prefix_mem_nbw hq (show K - 1 ≤ K by omega)
    have := h.unique v (mem_nbwLE hq1 (by omega)) (mem_nbwLE hwK le_rfl) (by rw [hq1h, hwKh, e])
    have := congrArg List.length this
    rw [length_of_mem_nbw hq1, length_of_mem_nbw hwK] at this
    omega
  · apply hg.firstStep_ne v hq hw (by omega) le_rfl hqh hqw
    rw [firstStep_pos_one hq (by omega), firstStep_pos_one hw (by omega), e]

/-- **Counting closed walks.** If `p · m = 2K + 1`, `p` prime, `1 ≤ m ≤ K + 1`, then
`p ∣ n · 3 · 2^K`. -/
theorem dvd (p m : ℕ) [Fact p.Prime] (hpm : p * m = 2 * K + 1) (hm1 : 1 ≤ m) (hmK : m ≤ K + 1) :
    p ∣ Fintype.card V * (3 * 2 ^ K) := by
  classical
  have hg := h.gir
  have hK := h.three_le
  let α := {c : ZMod (2 * K + 1) → V // NbC G (2 * K + 1) c}
  let f : α → α := fun c => ⟨fun i => c.1 (i + (m : ℕ)), c.2.shift _⟩
  have hfit : ∀ t (c : α), (f^[t] c).1 = fun i => c.1 (i + (t * m : ℕ)) := by
    intro t
    induction t with
    | zero => intro c; simp
    | succ t ih =>
      intro c
      rw [Function.iterate_succ_apply']
      funext i
      show (f^[t] c).1 (i + (m : ℕ)) = _
      rw [ih]
      show c.1 (i + ((m : ℕ) : ZMod (2 * K + 1)) + ((t * m : ℕ) : ZMod (2 * K + 1))) = _
      rw [add_assoc, ← Nat.cast_add, show m + t * m = (t + 1) * m by ring]
  have hfp : f^[p ^ 1] = id := by
    funext c
    apply Subtype.ext
    rw [hfit, pow_one, hpm, ZMod.natCast_self]
    simp
  have hmod := Equiv.Perm.card_fixedPoints_modEq hfp
  have hfix : Fintype.card (Function.fixedPoints f) = 0 := by
    rw [Fintype.card_eq_zero_iff]
    constructor
    rintro ⟨c, hc⟩
    have e : c.1 (0 + ((m : ℕ) : ZMod (2 * K + 1))) = c.1 0 :=
      congrFun (congrArg Subtype.val (show f c = c from hc)) 0
    exact hg.no_closed (c.1 0) (c.2.arc_mem 0 m) hm1 hmK (by rw [headD_arc, e])
  have hneg : ∀ t, t ≤ 2 * K + 1 →
      -((t : ℕ) : ZMod (2 * K + 1)) = ((2 * K + 1 - t : ℕ) : ZMod (2 * K + 1)) := by
    intro t ht
    apply neg_eq_of_add_eq_zero_left
    rw [← Nat.cast_add, show 2 * K + 1 - t + t = 2 * K + 1 by omega, ZMod.natCast_self]
  have hfib : ∀ v, #((univ : Finset α).filter fun c => c.1 0 = v) = 3 * 2 ^ K := by
    intro v
    rw [← card_nbw h.cubic v K]
    apply Finset.card_bij (fun c _ => arc c.1 0 (K + 1))
    · intro c hc
      rw [mem_filter] at hc
      rw [← hc.2]
      exact c.2.arc_mem 0 (K + 1)
    · intro c hc c' hc' he
      rw [mem_filter] at hc hc'
      have hlo : ∀ t, t ≤ K + 1 → c.1 t = c'.1 t := by
        intro t ht
        have e := c.2.pos_arc 0 ht (k := K + 1)
        have e' := c'.2.pos_arc 0 ht (k := K + 1)
        rw [he, hc.2, ← hc'.2, e'] at e
        simp only [zero_add] at e
        exact e.symm
      have hr := c.2.reflect.arc_mem 0 K
      have hr' := c'.2.reflect.arc_mem 0 K
      simp only [neg_zero, hc.2, hc'.2] at hr hr'
      have hK1 : -((K : ℕ) : ZMod (2 * K + 1)) = ((K + 1 : ℕ) : ZMod (2 * K + 1)) := by
        rw [hneg K (by omega), show 2 * K + 1 - K = K + 1 by omega]
      have ehr := h.unique v (mem_nbwLE hr le_rfl) (mem_nbwLE hr' le_rfl)
        (by rw [headD_arc, headD_arc]; simp only [zero_add, hK1]; exact hlo _ le_rfl)
      have hhi : ∀ t, t ≤ K → c.1 (-(t : ZMod (2 * K + 1))) = c'.1 (-(t : ZMod (2 * K + 1))) := by
        intro t ht
        have e := c.2.reflect.pos_arc 0 ht (k := K)
        have e' := c'.2.reflect.pos_arc 0 ht (k := K)
        simp only [neg_zero, hc.2, hc'.2, zero_add] at e e'
        rw [← e, ← e', ehr]
      apply Subtype.ext
      funext i
      rw [← ZMod.natCast_zmod_val i]
      have hi := ZMod.val_lt i
      rcases Nat.lt_or_ge (ZMod.val i) (K + 2) with hi' | hi'
      · exact hlo _ (by omega)
      · have := hhi (2 * K + 1 - ZMod.val i) (by omega)
        rwa [hneg _ (by omega), show 2 * K + 1 - (2 * K + 1 - ZMod.val i) = ZMod.val i by omega] at this
    · intro w hw
      obtain ⟨q, hq, hqh, hj1, hj2⟩ := h.close v hw
      set L := 2 * K + 1 with hL
      let g : ℕ → V := fun t => if t % L ≤ K + 1 then pos v w (t % L) else pos v q (L - t % L)
      have hgL : ∀ t, g (t % L) = g t := by intro t; simp only [g, Nat.mod_mod]
      have hglo : ∀ t, t ≤ K + 1 → g t = pos v w t := by
        intro t ht
        simp only [g, Nat.mod_eq_of_lt (show t < L by omega), ht, ↓reduceIte]
      have hghi : ∀ t, K + 1 ≤ t → t ≤ L → g t = pos v q (L - t) := by
        intro t ht1 ht2
        rcases Nat.lt_or_ge t L with ht | ht
        · rcases Nat.lt_or_ge (K + 1) t with ht' | ht'
          · simp only [g, Nat.mod_eq_of_lt ht, show ¬ t ≤ K + 1 by omega, ↓reduceIte]
          · obtain rfl : t = K + 1 := by omega
            rw [hglo _ le_rfl, pos_length hw, ← hqh, show L - (K + 1) = K by omega, pos_length hq]
        · obtain rfl : t = L := by omega
          rw [← hgL, Nat.mod_self, hglo 0 (by omega), pos_zero hw, Nat.sub_self, pos_zero hq]
      let c : ZMod L → V := fun i => g i.val
      have hcs : ∀ (i : ZMod L) (s : ℕ), c (i + s) = g (i.val + s) := by
        intro i s
        simp only [c]
        rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod, hgL]
      have hc1 : ∀ i : ZMod L, c (i + 1) = g (i.val + 1) := fun i => by
        rw [← hcs]; simp
      have hc2 : ∀ i : ZMod L, c (i + 2) = g (i.val + 2) := fun i => by
        rw [← hcs]; simp
      have hC : NbC G L c := by
        constructor
        · intro i
          rw [hc1]
          have hi := ZMod.val_lt i
          show G.Adj (g i.val) _
          rcases Nat.lt_or_ge (ZMod.val i) (K + 1) with hi' | hi'
          · rw [hglo _ hi'.le, hglo _ (by omega)]
            exact adj_pos hw hi'
          · rw [hghi _ hi' hi.le, hghi _ (by omega) (by omega)]
            have := adj_pos hq (show L - (ZMod.val i + 1) < K by omega)
            rw [show L - (ZMod.val i + 1) + 1 = L - ZMod.val i by omega] at this
            exact this.symm
        · intro i
          rw [hc2]
          have hi := ZMod.val_lt i
          show g i.val ≠ _
          rcases (show ZMod.val i + 2 ≤ K + 1 ∨ ZMod.val i = K ∨
              (K + 1 ≤ ZMod.val i ∧ ZMod.val i + 2 ≤ L) ∨ ZMod.val i + 1 = L by omega)
            with hi' | hi' | ⟨hi1, hi2⟩ | hi'
          · rw [hglo _ (by omega), hglo _ hi']
            intro e
            have := hg.pos_inj v hw le_rfl (by omega) (by omega) e
            omega
          · rw [hi', hglo _ (by omega), hghi _ (by omega) (by omega),
              show L - (K + 2) = K - 1 by omega]
            exact Ne.symm hj1
          · rw [hghi _ hi1 (by omega), hghi _ (by omega) hi2]
            intro e
            have := hg.pos_inj v hq (by omega) (by omega) (by omega) e
            omega
          · rw [hghi _ (by omega) (by omega), show L - ZMod.val i = 1 by omega,
              show ZMod.val i + 2 = 1 + L by omega, ← hgL, Nat.add_mod_right,
              Nat.mod_eq_of_lt (show 1 < L by omega), hglo 1 (by omega)]
            exact hj2
      have hc0 : c 0 = v := by
        simp only [c, ZMod.val_zero]
        rw [hglo 0 (by omega), pos_zero hw]
      refine ⟨⟨c, hC⟩, mem_filter.mpr ⟨mem_univ _, hc0⟩, ?_⟩
      have ha := hC.arc_mem 0 (K + 1)
      rw [hc0] at ha
      by_contra hne
      apply hg.firstStep_ne v ha hw le_rfl le_rfl _ hne
      · rw [firstStep_pos_one ha (by omega), firstStep_pos_one hw (by omega)]
        have := hC.pos_arc 0 (show 1 ≤ K + 1 by omega)
        rw [hc0] at this
        rw [this, hcs, ZMod.val_zero, zero_add, hglo 1 (by omega)]
      · have := hcs 0 (K + 1)
        rw [zero_add] at this
        rw [headD_arc, zero_add, this, ZMod.val_zero, zero_add, hglo _ le_rfl, pos_length hw]
  have hcard : Fintype.card α = Fintype.card V * (3 * 2 ^ K) := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := fun c : α => c.1 0)
      (t := univ) (fun _ _ => mem_univ _)]
    simp only [hfib, sum_const, card_univ, smul_eq_mul]
  rw [hfix, hcard] at hmod
  exact Nat.modEq_zero_iff_dvd.mp hmod

end Moore

/-- **No cubic Moore graph** of diameter `5 ≤ k ≤ 10`. -/
theorem no_moore (k : ℕ) (hk : 5 ≤ k) (hk10 : k ≤ 10) (m : ℕ) (G : SimpleGraph (Fin m))
    (hG : DegreeDiameter.HasDegreeDiameter G 3 k) (hreg : ∀ v, (G.neighborSet v).ncard = 3) :
    m ≠ 3 * 2 ^ k - 2 := by
  classical
  intro hm
  obtain ⟨-, hdiam⟩ := hG
  have hP : 32 ≤ 2 ^ k := by
    calc 32 = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hnc (w : Fin m) : (G.neighborSet w).ncard = G.degree w := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
  have hne : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hD : Moore G k := by
    refine ⟨⟨fun u v => (hdiam u v).choose.reachable⟩, fun w => by rw [← hnc w]; exact hreg w,
      fun x w => ?_, ?_, by omega⟩
    · obtain ⟨p, hp⟩ := hdiam x w
      exact (dist_le p).trans hp
    · rw [Fintype.card_fin, hm, Nat.cast_sub (by omega)]
      push_cast; ring
  have key : ∀ p q : ℕ, Fact p.Prime → p * q = 2 * k + 1 → 1 ≤ q → q ≤ k + 1 →
      p ∣ (3 * 2 ^ k - 2) * (3 * 2 ^ k) := by
    intro p q _ h1 h2 h3
    have := hD.dvd p q h1 h2 h3
    rwa [Fintype.card_fin, hm] at this
  interval_cases k
  · exact absurd (key 11 1 ⟨by norm_num⟩ rfl le_rfl (by norm_num)) (by norm_num)
  · exact absurd (key 13 1 ⟨by norm_num⟩ rfl le_rfl (by norm_num)) (by norm_num)
  · exact absurd (key 5 3 ⟨by norm_num⟩ rfl (by norm_num) (by norm_num)) (by norm_num)
  · exact absurd (key 17 1 ⟨by norm_num⟩ rfl le_rfl (by norm_num)) (by norm_num)
  · exact absurd (key 19 1 ⟨by norm_num⟩ rfl le_rfl (by norm_num)) (by norm_num)
  · exact absurd (key 7 3 ⟨by norm_num⟩ rfl (by norm_num) (by norm_num)) (by norm_num)

/-- `N(3, k) ≤ M - 2` for `5 ≤ k ≤ 10`: the Moore bound, parity, and `no_moore`. -/
theorem upper_M2 (k : ℕ) (hk : 5 ≤ k) (hk10 : k ≤ 10) :
    DegreeDiameter.UpperBound 3 k (3 * 2 ^ k - 4) := by
  intro m G hG
  classical
  have hM := DegreeDiameterMoore.upper 3 k m G hG
  have hs : ∀ n, ∑ j ∈ range n, (3 - 1) ^ j + 1 = 2 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, pow_succ]; norm_num at ih ⊢; omega
  have hsk := hs k
  obtain ⟨hdeg0, hdiam0⟩ := hG
  have hnc (w : Fin m) : (G.neighborSet w).ncard = G.degree w := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
  have hdeg (w : Fin m) : G.degree w ≤ 3 := (hnc w).symm.le.trans (hdeg0 w)
  have hP : 32 ≤ 2 ^ k := by
    calc 32 = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hPeven : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ']; congr 1; omega
  by_cases hreg : ∀ v, G.degree v = 3
  · have hsum := G.sum_degrees_eq_twice_card_edges
    simp only [hreg, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    have h0 := no_moore k hk hk10 m G ⟨hdeg0, hdiam0⟩ fun v => (hnc v).trans (hreg v)
    omega
  · push Not at hreg
    obtain ⟨v, hv⟩ := hreg
    have hv2 : G.degree v ≤ 2 := by have := hdeg v; omega
    have huniv : DegreeDiameterMoore.ball G v k = univ := by
      ext w
      simp only [mem_univ, iff_true, DegreeDiameterMoore.mem_ball]
      exact hdiam0 w v
    have := DegreeDiameterCubicReduce.card_ball_le_of_degree_le_two hdeg v hv2 k
    rw [huniv, card_univ, Fintype.card_fin] at this
    have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega

end LeapsInBounds.Proofs.CubicMoore
