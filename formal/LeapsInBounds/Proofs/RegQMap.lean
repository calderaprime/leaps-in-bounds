module

public import LeapsInBounds.Proofs.RegQGeo
public import LeapsInBounds.Proofs.RegQNodes
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic

/-!
# The region of a short cycle in a regular graph, 2: the map

`RMap T G key Φ`: the map `Φ` from the nodes to the vertices sends the `r` neighbours of an inner node bijectively to the
neighbours of its image, and the children of a node outside the cycle are in the order given by `key`.
* `exists_rmap`: every cycle of length `T.g`, with any numbering of the other neighbours of its vertices, has such a map.
* `RMap.dist_le`, `RMap.dist_ge`: bounds for the distances of the images from the region distances; `RMap.sep`: nodes at
  region distance less than `g` have different images; `RMap.onto`: every vertex is the image of an inner node.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace LeapsInBounds.Proofs.RegQ

open SimpleGraph Finset LeapsInBounds.Proofs.CubicLayers LeapsInBounds.Proofs.CubicCycles
open LeapsInBounds.Proofs.CubicRegD (NBP allB lo0)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {κ : Type*} [LinearOrder κ]

/-- The map of the region. -/
structure RMap (T : RegT) (G : SimpleGraph V) (key : V → κ) (Φ : ℕ → V) : Prop where
  adj : ∀ x i, x < T.K → i < T.r → G.Adj (Φ x) (Φ (T.nb x i))
  inj : ∀ x i j, x < T.K → i < T.r → j < T.r → Φ (T.nb x i) = Φ (T.nb x j) → i = j
  ord : ∀ x i, x < T.K → T.cy x = 0 → 1 ≤ i → i + 1 < T.r → key (Φ (T.nb x i)) ≤ key (Φ (T.nb x (i + 1)))

/-! ### Reading the checks -/

lemma allB_iff {n : ℕ} {f : ℕ → Bool} : allB n f = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [allB]
  | succ n ih =>
    have : allB (n + 1) f = (f n && allB n f) := rfl
    rw [this, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      · exact h2 i h
      · exact h1
    · exact fun h => ⟨h n (by omega), fun i hi => h i (by omega)⟩

lemma anyB_iff {n : ℕ} {f : ℕ → Bool} : anyB n f = true ↔ ∃ i < n, f i = true := by
  induction n with
  | zero => simp [anyB]
  | succ n ih =>
    have : anyB (n + 1) f = (f n || anyB n f) := rfl
    rw [this, Bool.or_eq_true, ih]
    constructor
    · rintro (h | ⟨i, hi, h⟩)
      · exact ⟨n, by omega, h⟩
      · exact ⟨i, by omega, h⟩
    · rintro ⟨i, hi, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h1 | rfl
      · exact Or.inr ⟨i, h1, h⟩
      · exact Or.inl h

lemma beq_iff {a b : ℕ} : Nat.beq a b = true ↔ a = b := by
  constructor
  · exact Nat.eq_of_beq_eq_true
  · rintro rfl; exact Nat.beq_refl a

lemma nbeq_iff {a b : ℕ} : (!Nat.beq a b) = true ↔ a ≠ b := by
  rw [Bool.not_eq_true', ← Bool.not_eq_true, beq_iff]

namespace RegT

variable {T : RegT}

lemma nbB_iff {a b : ℕ} : T.nbB a b = true ↔ a < T.K ∧ ∃ i < T.r, T.nb a i = b := by
  simp only [nbB, Bool.and_eq_true, anyB_iff, beq_iff, Nat.blt_eq]

/-- What the checks say. -/
structure Ok (T : RegT) : Prop where
  KN : T.K ≤ T.N
  r2 : 2 ≤ T.r
  lt : ∀ x < T.K, ∀ i < T.r, T.nb x i < T.N
  symm : ∀ x < T.K, ∀ i < T.r, (T.K ≤ T.nb x i ∧ T.nb (T.nb x i) 0 = x) ∨ T.nbB (T.nb x i) x = true
  ne : ∀ x < T.K, ∀ i < T.r, ∀ j < i, T.nb x i ≠ T.nb x j
  cyc : ∀ j < T.g, T.sr j < T.K ∧ T.cy (T.sr j) = j + 1 ∧
    ((T.nb (T.sr j) 0 = T.sr ((j + (T.g - 1)) % T.g) ∧ T.nb (T.sr j) 1 = T.sr ((j + 1) % T.g)) ∨
      (T.nb (T.sr j) 1 = T.sr ((j + (T.g - 1)) % T.g) ∧ T.nb (T.sr j) 0 = T.sr ((j + 1) % T.g)))
  cyN : ∀ x < T.N, T.cy x ≠ 0 → T.cy x ≤ T.g ∧ T.sr (T.cy x - 1) = x
  kid : ∀ x < T.K, ∀ i < T.r, (if T.cy x = 0 then 1 else 2) ≤ i → T.cy (T.nb x i) = 0 ∧ T.nb (T.nb x i) 0 = x
  par : ∀ w < T.N, w ≠ 0 → T.nbB (T.nb w 0) w = true
  parlt : ∀ w < T.N, T.cy w = 0 → T.nb w 0 < w
  rd0 : ∀ z < T.K, T.rd z z = 0
  hop : ∀ z < T.K, ∀ w < T.N, w ≠ z → ∃ i < T.r, T.hopB w z (T.nb w i) = true
  K0 : 0 < T.K
  onto : ∀ x < T.K, T.rd x 0 < T.d → ∀ i < T.r, T.nb x i < T.K ∧ T.rd (T.nb x i) 0 ≤ T.rd x 0 + 1
  cand : ∀ x < T.K, cdB T x = false → ∀ z < x, T.rd x z < T.g

lemma ok_spec (h : T.ok = true) : Ok T := by
  simp only [ok, ckNb, ckCyc, ckKid, ckPar, ckRd, ckOnto, ckCand, Bool.and_eq_true, allB_iff, anyB_iff, Bool.or_eq_true,
    beq_iff, nbeq_iff, Nat.blt_eq, Nat.ble_eq, Nat.succ_eq_add_one, Nat.pred_eq_sub_one, Nat.add_eq] at h
  obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5⟩, h6, h7, h8, ⟨h9, h10⟩, h11⟩ := h
  refine ⟨h1, h2, fun x hx i hi => (h3 x hx i hi).1, fun x hx i hi => (h3 x hx i hi).2.1, fun x hx i hi => (h3 x hx i hi).2.2,
    h4, fun x hx h0 => ?_, fun x hx i hi hl => ?_, fun w hw h0 => ?_, fun w hw h0 => ?_, fun z hz => (h8 z hz).1,
    fun z hz w hw hne => ?_, h9, fun x hx hd => ?_, fun x hx hc => ?_⟩
  · rcases h5 x hx with h | h
    · exact absurd h h0
    · exact h
  · rcases h6 x hx i hi with h | h
    · by_cases hc : T.cy x = 0
      · rw [if_pos hc] at hl; rw [hc] at h; have : i < 1 := h; omega
      · rw [if_neg hc] at hl
        have hb : Nat.beq (T.cy x) 0 = false := by rw [← Bool.not_eq_true, beq_iff]; exact hc
        rw [hb] at h; have : i < 2 := h; omega
    · exact h
  · rcases (h7 w hw).1 with h | h
    · exact absurd h h0
    · exact h
  · rcases (h7 w hw).2 with h | h
    · exact absurd h0 h
    · exact h
  · rcases (h8 z hz).2 w hw with h | h
    · exact absurd h hne
    · exact h
  · rcases h10 x hx with h | h
    · omega
    · exact h
  · rcases h11 x hx with h | h
    · rw [hc] at h; exact absurd h (by decide)
    · exact h

variable (h : Ok T)
include h

namespace Ok

lemma nb_inj {x i j : ℕ} (hx : x < T.K) (hi : i < T.r) (hj : j < T.r) (e : T.nb x i = T.nb x j) : i = j := by
  rcases Nat.lt_trichotomy i j with h1 | h1 | h1
  · exact absurd e.symm (h.ne x hx j hj i h1)
  · exact h1
  · exact absurd e (h.ne x hx i hi j h1)

/-- Adjacency of inner nodes is symmetric. -/
lemma nbB_symm {x u : ℕ} (hx : T.nbB x u = true) (hu : u < T.K) : T.nbB u x = true := by
  obtain ⟨hxK, i, hi, rfl⟩ := nbB_iff.mp hx
  rcases h.symm x hxK i hi with h1 | h1
  · omega
  · exact h1

/-- The parent of an outer node is its only neighbour. -/
lemma nb_leaf {x u : ℕ} (hx : T.nbB x u = true) (hu : T.K ≤ u) : T.nb u 0 = x := by
  obtain ⟨hxK, i, hi, rfl⟩ := nbB_iff.mp hx
  rcases h.symm x hxK i hi with h1 | h1
  · exact h1.2
  · have := (nbB_iff.mp h1).1; omega

end Ok

end RegT

/-! ### Construction -/

/-- The elements of a finite set in the order of `key`. -/
lemma exists_sorted (key : V → κ) (v₀ : V) (S : Finset V) : ∃ f : ℕ → V, (∀ i < #S, f i ∈ S) ∧
    (∀ i < #S, ∀ j < #S, f i = f j → i = j) ∧ ∀ i, i + 1 < #S → key (f i) ≤ key (f (i + 1)) := by
  let e := S.equivFin.symm
  let k : Fin #S → κ := fun i => key (e i)
  have hm := Tuple.monotone_sort k
  refine ⟨fun i => if h : i < #S then e (Tuple.sort k ⟨i, h⟩) else v₀, fun i hi => ?_, fun i hi j hj he => ?_, fun i hi => ?_⟩
  · simp only [dif_pos hi]; exact (e _).2
  · simp only [dif_pos hi, dif_pos hj] at he
    have := (Tuple.sort k).injective (e.injective (Subtype.ext he))
    exact congrArg Fin.val this
  · simp only [dif_pos hi, dif_pos (show i < #S by omega)]
    exact hm (show (⟨i, by omega⟩ : Fin #S) ≤ ⟨i + 1, hi⟩ from Nat.le_succ i)

/-- The neighbours of `v` other than `u`, in the order of `key`. -/
lemma exists_kid {r : ℕ} (hr : ∀ v, G.degree v = r) (key : V → κ) : ∃ kid : V → V → ℕ → V, ∀ v u, G.Adj v u →
    (∀ i < r - 1, G.Adj v (kid v u i) ∧ kid v u i ≠ u) ∧ (∀ i < r - 1, ∀ j < r - 1, kid v u i = kid v u j → i = j) ∧
      ∀ i, i + 1 < r - 1 → key (kid v u i) ≤ key (kid v u (i + 1)) := by
  have H : ∀ v u, ∃ f : ℕ → V, G.Adj v u → (∀ i < r - 1, G.Adj v (f i) ∧ f i ≠ u) ∧
      (∀ i < r - 1, ∀ j < r - 1, f i = f j → i = j) ∧ ∀ i, i + 1 < r - 1 → key (f i) ≤ key (f (i + 1)) := by
    intro v u
    obtain ⟨f, h1, h2, h3⟩ := exists_sorted key v ((G.neighborFinset v).erase u)
    refine ⟨f, fun hvu => ?_⟩
    have hc : #((G.neighborFinset v).erase u) = r - 1 := by
      rw [card_erase_of_mem ((mem_neighborFinset _ _ _).mpr hvu), card_neighborFinset_eq_degree, hr v]
    rw [hc] at h1 h2 h3
    refine ⟨fun i hi => ?_, h2, h3⟩
    have := h1 i hi
    rw [mem_erase, mem_neighborFinset] at this
    exact ⟨this.2, this.1⟩
  choose kid hkid using H
  exact ⟨kid, hkid⟩

/-- The number of `w` among the neighbours of its parent. -/
noncomputable def ix (T : RegT) (w : ℕ) : ℕ := sInf {i | i < T.r ∧ T.nb (T.nb w 0) i = w}

/-- The map: `c` on the cycle, `y j` on the other neighbours of `c j`, `kid` for the children of the other nodes. -/
noncomputable def phi (T : RegT) (c : ℕ → V) (y : ℕ → ℕ → V) (kid : V → V → ℕ → V) (w : ℕ) : V :=
  if T.cy w ≠ 0 then c (T.cy w - 1) else
    if h : T.nb w 0 < w then
      if T.cy (T.nb w 0) ≠ 0 then y (T.cy (T.nb w 0) - 1) (ix T w - 2) else
        if h2 : T.nb (T.nb w 0) 0 < T.nb w 0 then
          kid (phi T c y kid (T.nb w 0)) (phi T c y kid (T.nb (T.nb w 0) 0)) (ix T w - 1)
        else c 0
    else c 0
termination_by w
decreasing_by all_goals omega

/-- **The map exists** for every cycle of length `T.g` and every numbering `y` of the other neighbours of its vertices. -/
theorem exists_rmap {T : RegT} (hT : T.ok = true) (hr : ∀ v, G.degree v = T.r) (hL : 3 ≤ T.g)
    {c : ZMod T.g → V} (hc : IsCycleMap G T.g c) {y : ZMod T.g → ℕ → V}
    (hy : ∀ k, ∀ i < T.r - 2, G.Adj (c k) (y k i) ∧ y k i ≠ c (k + 1) ∧ y k i ≠ c (k - 1))
    (hyi : ∀ k, ∀ i < T.r - 2, ∀ j < T.r - 2, y k i = y k j → i = j) (key : V → κ) :
    ∃ Φ : ℕ → V, RMap T G key Φ ∧ ∀ j < T.g, Φ (T.sr j) = c j ∧ ∀ i < T.r - 2, Φ (T.nb (T.sr j) (i + 2)) = y j i := by
  have h := RegT.ok_spec hT
  have hr2 := h.r2
  obtain ⟨kid, hkid⟩ := exists_kid hr key
  let Φ : ℕ → V := phi T (fun j => c j) (fun j => y j) kid
  have hΦ : ∀ w, Φ w = phi T (fun j => c j) (fun j => y j) kid w := fun _ => rfl
  -- on the cycle
  have P1 : ∀ j < T.g, Φ (T.sr j) = c j := fun j hj => by
    rw [hΦ, phi, if_pos (by rw [(h.cyc j hj).2.1]; omega), (h.cyc j hj).2.1, Nat.add_sub_cancel]
  -- children
  have P2 : ∀ x < T.K, ∀ i < T.r, (if T.cy x = 0 then 1 else 2) ≤ i →
      T.cy (T.nb x i) = 0 ∧ T.nb (T.nb x i) 0 = x ∧ ix T (T.nb x i) = i ∧ x < T.nb x i := by
    intro x hx i hi hl
    obtain ⟨h1, h2⟩ := h.kid x hx i hi hl
    refine ⟨h1, h2, ?_, ?_⟩
    · unfold ix
      rw [h2]
      have hm : sInf {i' | i' < T.r ∧ T.nb x i' = T.nb x i} ∈ {i' | i' < T.r ∧ T.nb x i' = T.nb x i} :=
        Nat.sInf_mem ⟨i, hi, rfl⟩
      exact h.nb_inj hx hm.1 hi hm.2
    · have := h.parlt _ (h.lt x hx i hi) h1
      rwa [h2] at this
  have P3 : ∀ j < T.g, ∀ i < T.r, 2 ≤ i → Φ (T.nb (T.sr j) i) = y j (i - 2) := by
    intro j hj i hi h2
    obtain ⟨hK, hcy, -⟩ := h.cyc j hj
    obtain ⟨h3, h4, h5, h6⟩ := P2 _ hK i hi (by rw [if_neg (by omega)]; exact h2)
    rw [hΦ, phi, if_neg (not_not.mpr h3), dif_pos (by rw [h4]; exact h6), if_pos (by rw [h4, hcy]; omega), h4, hcy, h5,
      Nat.add_sub_cancel]
  have P4 : ∀ x < T.K, T.cy x = 0 → ∀ i < T.r, 1 ≤ i → Φ (T.nb x i) = kid (Φ x) (Φ (T.nb x 0)) (i - 1) := by
    intro x hx h0 i hi h1
    obtain ⟨h3, h4, h5, h6⟩ := P2 _ hx i hi (by rw [if_pos h0]; exact h1)
    rw [hΦ, phi, if_neg (not_not.mpr h3), dif_pos (by rw [h4]; exact h6), if_neg (by rw [h4, h0]; omega),
      dif_pos (by rw [h4]; exact h.parlt x (hx.trans_le h.KN) h0), h4, h5]
  have cyx : ∀ x < T.N, T.cy x ≠ 0 → ∃ j < T.g, x = T.sr j := fun x hx h0 => by
    obtain ⟨h1, h2⟩ := h.cyN x hx h0
    exact ⟨T.cy x - 1, by omega, h2.symm⟩
  -- a node outside the cycle is adjacent to its parent
  have P5 : ∀ x < T.K, T.cy x = 0 → G.Adj (Φ x) (Φ (T.nb x 0)) := by
    intro x
    induction x using Nat.strong_induction_on with
    | _ x ih =>
      intro hx h0
      have hlt := h.parlt x (hx.trans_le h.KN) h0
      obtain ⟨hp, i, hi, he⟩ := RegT.nbB_iff.mp (h.par x (hx.trans_le h.KN) (by omega))
      by_cases hc0 : T.cy (T.nb x 0) = 0
      · have h1 : 1 ≤ i := by
          rcases Nat.eq_zero_or_pos i with rfl | h1
          · have := h.parlt _ (hp.trans_le h.KN) hc0; omega
          · exact h1
        have h2 := P4 _ hp hc0 i hi h1
        rw [he] at h2
        rw [h2]
        exact (((hkid _ _ (ih _ hlt hp hc0)).1 (i - 1) (by omega)).1).symm
      · obtain ⟨j, hj, hjx⟩ := cyx _ (hp.trans_le h.KN) hc0
        have h1 : 2 ≤ i := by
          by_contra h2
          have h3 : i = 0 ∨ i = 1 := by omega
          have h4 : ∀ m, T.sr (m % T.g) ≠ x := fun m e => by
            have := (h.cyc (m % T.g) (Nat.mod_lt _ (by omega))).2.1
            rw [e, h0] at this; omega
          rw [hjx] at he
          rcases h3 with rfl | rfl <;> rcases (h.cyc j hj).2.2 with ⟨h5, h6⟩ | ⟨h5, h6⟩
          · exact h4 _ (h5.symm.trans he)
          · exact h4 _ (h6.symm.trans he)
          · exact h4 _ (h6.symm.trans he)
          · exact h4 _ (h5.symm.trans he)
        have h2 := P3 j hj i hi h1
        rw [← hjx, he] at h2
        rw [h2, hjx, P1 j hj]
        exact ((hy j (i - 2) (by omega)).1).symm
  -- the neighbours on the cycle
  have hsub : ((T.g - 1 : ℕ) : ZMod T.g) = -1 := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one, zero_sub]
  have hnx : ∀ j < T.g, Φ (T.sr ((j + 1) % T.g)) = c (j + 1) := fun j _ => by
    rw [P1 _ (Nat.mod_lt _ (by omega)), ZMod.natCast_mod]; push_cast; rfl
  have hpv : ∀ j < T.g, Φ (T.sr ((j + (T.g - 1)) % T.g)) = c (j - 1) := fun j _ => by
    rw [P1 _ (Nat.mod_lt _ (by omega)), ZMod.natCast_mod, Nat.cast_add, hsub, sub_eq_add_neg]
  have cadj : ∀ k : ZMod T.g, G.Adj (c k) (c (k - 1)) := fun k => by
    have := hc.adj (k - 1); rw [sub_add_cancel] at this; exact this.symm
  have cne : ∀ k : ZMod T.g, c (k - 1) ≠ c (k + 1) := fun k e => by
    have h1 := hc.inj e
    have h2 : ((2 : ℕ) : ZMod T.g) = 0 := by push_cast; linear_combination -h1
    rw [ZMod.natCast_eq_zero_iff] at h2
    have := Nat.le_of_dvd (by norm_num) h2
    omega
  refine ⟨Φ, ⟨?_, ?_, ?_⟩, fun j hj => ⟨P1 j hj, fun i hi => ?_⟩⟩
  · intro x i hx hi
    by_cases h0 : T.cy x = 0
    · rcases Nat.eq_zero_or_pos i with rfl | h1
      · exact P5 x hx h0
      · rw [P4 x hx h0 i hi h1]
        exact ((hkid _ _ (P5 x hx h0)).1 (i - 1) (by omega)).1
    · obtain ⟨j, hj, rfl⟩ := cyx x (hx.trans_le h.KN) h0
      rcases Nat.lt_or_ge i 2 with h1 | h1
      · rw [P1 j hj]
        obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        · rcases (h.cyc j hj).2.2 with ⟨h5, h6⟩ | ⟨h5, h6⟩
          · rw [h5, hpv j hj]; exact cadj _
          · rw [h6, hnx j hj]; exact hc.adj _
        · rcases (h.cyc j hj).2.2 with ⟨h5, h6⟩ | ⟨h5, h6⟩
          · rw [h6, hnx j hj]; exact hc.adj _
          · rw [h5, hpv j hj]; exact cadj _
      · rw [P3 j hj i hi h1, P1 j hj]; exact (hy j (i - 2) (by omega)).1
  · intro x
    -- it is enough to compare `i < j`
    have red : (∀ i j, x < T.K → j < T.r → i < j → Φ (T.nb x i) ≠ Φ (T.nb x j)) → ∀ i j, x < T.K → i < T.r → j < T.r →
        Φ (T.nb x i) = Φ (T.nb x j) → i = j := by
      intro H i j hx hi hj e
      rcases Nat.lt_trichotomy i j with h1 | h1 | h1
      · exact absurd e (H i j hx hj h1)
      · exact h1
      · exact absurd e.symm (H j i hx hi h1)
    refine red fun i j hx hj hij e => ?_
    by_cases h0 : T.cy x = 0
    · obtain ⟨k1, k2, -⟩ := hkid _ _ (P5 x hx h0)
      rw [P4 x hx h0 j hj (by omega)] at e
      rcases Nat.eq_zero_or_pos i with rfl | h1
      · exact (k1 (j - 1) (by omega)).2 e.symm
      · rw [P4 x hx h0 i (by omega) h1] at e
        have := k2 (i - 1) (by omega) (j - 1) (by omega) e
        omega
    · obtain ⟨m, hm, rfl⟩ := cyx x (hx.trans_le h.KN) h0
      rcases Nat.lt_or_ge j 2 with h1 | h1
      · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
        rcases (h.cyc m hm).2.2 with ⟨h5, h6⟩ | ⟨h5, h6⟩
        · rw [h5, h6, hpv m hm, hnx m hm] at e; exact cne _ e
        · rw [h5, h6, hpv m hm, hnx m hm] at e; exact cne _ e.symm
      · rw [P3 m hm j hj h1] at e
        obtain ⟨-, h7, h8⟩ := hy m (j - 2) (by omega)
        rcases Nat.lt_or_ge i 2 with h2 | h2
        · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
          · rcases (h.cyc m hm).2.2 with ⟨h5, h6⟩ | ⟨h5, h6⟩
            · rw [h5, hpv m hm] at e; exact h8 e.symm
            · rw [h6, hnx m hm] at e; exact h7 e.symm
          · rcases (h.cyc m hm).2.2 with ⟨h5, h6⟩ | ⟨h5, h6⟩
            · rw [h6, hnx m hm] at e; exact h7 e.symm
            · rw [h5, hpv m hm] at e; exact h8 e.symm
        · rw [P3 m hm i (by omega) h2] at e
          have := hyi m (i - 2) (by omega) (j - 2) (by omega) e
          omega
  · intro x i hx h0 h1 hi
    rw [P4 x hx h0 i (by omega) h1, P4 x hx h0 (i + 1) hi (by omega)]
    have := (hkid _ _ (P5 x hx h0)).2.2 (i - 1) (by omega)
    rwa [show i - 1 + 1 = i by omega] at this
  · have := P3 j hj (i + 2) (by omega) (by omega)
    rwa [Nat.add_sub_cancel] at this

/-! ### Distances and representatives -/

lemma lo0_eq (g d : ℕ) : lo0 g d = min d (g - d) := by
  unfold lo0
  cases h : Nat.ble d (Nat.sub g d) with
  | true => rw [cond_true]; exact (min_eq_left (Nat.le_of_ble_eq_true h)).symm
  | false =>
    have : ¬ d ≤ g - d := fun h' => by
      rw [show Nat.ble d (Nat.sub g d) = true from Nat.ble_eq_true_of_le h'] at h
      exact absurd h (by decide)
    rw [cond_false, min_eq_right (by omega)]; rfl

/-- The least inner node with image `v`. -/
noncomputable def rep (K : ℕ) (Φ : ℕ → V) (v : V) : ℕ := sInf {x | x < K ∧ Φ x = v}

namespace RMap

variable {T : RegT} {key : V → κ} {Φ : ℕ → V} (m : RMap T G key Φ)
include m

lemma adj_of {a b : ℕ} (h : T.adB a b = true) : G.Adj (Φ a) (Φ b) := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · obtain ⟨hi, i, h3, rfl⟩ := RegT.nbB_iff.mp h; exact m.adj a i hi h3
  · obtain ⟨hi, i, h3, rfl⟩ := RegT.nbB_iff.mp h; exact (m.adj b i hi h3).symm

/-- Different neighbours of a node have different images. -/
lemma ne_of {v a b : ℕ} (ha : T.nbB v a = true) (hb : T.nbB v b = true) (hab : a ≠ b) :
    Φ a ≠ Φ b := by
  obtain ⟨hi, i, h3, rfl⟩ := RegT.nbB_iff.mp ha
  obtain ⟨-, j, hj, rfl⟩ := RegT.nbB_iff.mp hb
  exact fun e => hab (by rw [m.inj v i j hi h3 hj e])

/-- The neighbours of the image are the images of the neighbours. -/
lemma image_nb (hr : ∀ v, G.degree v = T.r) {v : ℕ} (hv : v < T.K) :
    (range T.r).image (fun i => Φ (T.nb v i)) = G.neighborFinset (Φ v) := by
  apply eq_of_subset_of_card_le
  · intro u hu
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
    rw [mem_neighborFinset]
    exact m.adj v i hv (mem_range.mp hi)
  · rw [card_neighborFinset_eq_degree, hr, card_image_of_injOn, card_range]
    intro i hi j hj e
    exact m.inj v i j hv (mem_range.mp hi) (mem_range.mp hj) e

lemma exists_nb (hr : ∀ v, G.degree v = T.r) {v : ℕ} (hv : v < T.K) {w : V} (hw : G.Adj (Φ v) w) :
    ∃ i < T.r, Φ (T.nb v i) = w := by
  have := (mem_neighborFinset G (Φ v) w).mpr hw
  rw [← m.image_nb hr hv] at this
  obtain ⟨i, hi, rfl⟩ := mem_image.mp this
  exact ⟨i, mem_range.mp hi, rfl⟩

/-- Counting neighbours with a property. -/
lemma card_nb (hr : ∀ v, G.degree v = T.r) {v : ℕ} (hv : v < T.K) (p : V → Prop) [DecidablePred p] :
    #((G.neighborFinset (Φ v)).filter p) = #((range T.r).filter fun i => p (Φ (T.nb v i))) := by
  rw [← m.image_nb hr hv, filter_image]
  exact card_image_of_injOn fun i hi j hj e =>
    m.inj v i j hv (mem_range.mp (mem_filter.mp hi).1) (mem_range.mp (mem_filter.mp hj).1) e

variable (h : RegT.Ok T)
include h

/-- Region distances are realised by non-backtracking walks. -/
theorem nbp : ∀ (d w z : ℕ), z < T.K → w < T.N → w ≠ z → T.rd w z = d →
    ∃ u, T.hopB w z u = true ∧ NBP G (Φ z) (Φ u) (Φ w) d := by
  intro d
  induction d with
  | zero =>
    intro w z hz hw hne hd
    obtain ⟨i, -, hu⟩ := h.hop z hz w hw hne
    simp only [RegT.hopB, Bool.and_eq_true, beq_iff] at hu
    omega
  | succ d ih =>
    intro w z hz hw hne hd
    obtain ⟨i, -, hu⟩ := h.hop z hz w hw hne
    refine ⟨T.nb w i, hu, ?_⟩
    generalize T.nb w i = u at hu ⊢
    simp only [RegT.hopB, Bool.and_eq_true, beq_iff, Bool.or_eq_true, nbeq_iff, Nat.succ_eq_add_one] at hu
    obtain ⟨h1, h2, h3⟩ := hu
    have huw : G.Adj (Φ u) (Φ w) := m.adj_of (by unfold RegT.adB; rw [h1]; rfl)
    by_cases huz : u = z
    · subst huz
      rw [h.rd0 u hz] at h2
      obtain rfl : d = 0 := by omega
      exact NBP.one huw
    · have hud : T.rd u z = d := by omega
      have huK : u < T.K := (RegT.nbB_iff.mp h1).1
      obtain ⟨u', hu', hp⟩ := ih u z hz (huK.trans_le h.KN) huz hud
      simp only [RegT.hopB, Bool.and_eq_true, beq_iff, Nat.succ_eq_add_one] at hu'
      have h5 : T.nbB u u' = true := h.nbB_symm hu'.1 huK
      have hne' : w ≠ u' := by rintro rfl; omega
      exact hp.step huw (m.ne_of h1 h5 hne')

variable {n : ℕ} (hg : Geo G n T.g T.r T.d)
include hg

theorem dist_le {w z : ℕ} (hz : z < T.K) (hw : w < T.N) : G.dist (Φ w) (Φ z) ≤ T.rd w z := by
  by_cases hne : w = z
  · subst hne; rw [dist_self]; exact Nat.zero_le _
  · obtain ⟨u, -, hp⟩ := m.nbp h _ w z hz hw hne rfl
    rw [dist_comm]; exact hg.nbp_le hp

theorem dist_ge {w z : ℕ} (hz : z < T.K) (hw : w < T.N) :
    lo0 T.g (T.rd w z) ≤ G.dist (Φ w) (Φ z) := by
  rw [lo0_eq]
  by_cases hne : w = z
  · subst hne
    rw [h.rd0 w hz]; simp
  · obtain ⟨u, -, hp⟩ := m.nbp h _ w z hz hw hne rfl
    rw [dist_comm]
    exact hg.nbp_ge hp

/-- **Separation.** Different nodes at region distance less than `g` have different images. -/
theorem sep {w z : ℕ} (hz : z < T.K) (hw : w < T.N) (hne : w ≠ z) (hd : T.rd w z < T.g) :
    Φ w ≠ Φ z := by
  intro e
  have h1 := m.dist_ge h hg hz hw
  rw [e, dist_self, lo0_eq] at h1
  have h2 : T.rd w z ≠ 0 := by
    intro h0
    obtain ⟨u, hu, -⟩ := m.nbp h _ w z hz hw hne rfl
    simp only [RegT.hopB, Bool.and_eq_true, beq_iff, Nat.succ_eq_add_one] at hu
    omega
  omega

/-- **Onto.** Every vertex is the image of an inner node. -/
theorem onto (v : V) : ∃ x < T.K, Φ x = v := by
  have key : ∀ j ≤ T.d, ∀ v, G.dist (Φ 0) v = j → ∃ x < T.K, Φ x = v ∧ T.rd x 0 ≤ j := by
    intro j
    induction j with
    | zero =>
      intro _ v hv
      exact ⟨0, h.K0, (hg.eq_of_dist hv).symm, (h.rd0 0 h.K0).le⟩
    | succ j ih =>
      intro hj v hv
      obtain ⟨b, hb, hd⟩ := hg.pred (s := Φ 0) (a := v) (by omega)
      obtain ⟨x, hx, rfl, hxd⟩ := ih (by omega) b (by omega)
      obtain ⟨i, hi, rfl⟩ := m.exists_nb hg.reg hx hb.symm
      have := h.onto x hx (by omega) i hi
      exact ⟨_, this.1, rfl, by omega⟩
  obtain ⟨x, hx, hxv, -⟩ := key _ (hg.diam (Φ 0) v) v rfl
  exact ⟨x, hx, hxv⟩

lemma rep_spec (v : V) : rep T.K Φ v < T.K ∧ Φ (rep T.K Φ v) = v :=
  Nat.sInf_mem (s := {x | x < T.K ∧ Φ x = v}) (by
    obtain ⟨x, hx⟩ := m.onto h hg v; exact ⟨x, hx⟩)

omit m h hg in
lemma rep_le {x : ℕ} (hx : x < T.K) : rep T.K Φ (Φ x) ≤ x :=
  Nat.sInf_le (show x ∈ {y | y < T.K ∧ Φ y = Φ x} from ⟨hx, rfl⟩)

end RMap

end LeapsInBounds.Proofs.RegQ
