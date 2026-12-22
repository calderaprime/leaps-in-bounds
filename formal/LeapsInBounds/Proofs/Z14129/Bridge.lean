/- Bridge from row masks to the Leaps statement. This module is
   deliberately separate from the mask-model proof modules: it uses
   Mathlib (Finset) and its own copies of the mask definitions
   (`ka`, `pack`, `K44`, `weight`, copied verbatim from the proof
   modules), so the top module can apply
   `Hs89.upper_14_4_129_of_mask` to `Hs88.upper129_mask` by
   definitional equality of the two mask models. -/
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import LeapsInBounds.Statements.Zarankiewicz

namespace Hs89
open LeapsInBounds.Zarankiewicz

def ka : Nat -> Nat -> Nat
  | 0, _ => 0
  | n + 1, y => ka n y + (if Nat.testBit y n then 1 else 0)
def pack (l : List Nat) (f : Nat -> Bool) : Nat :=
  match l with
  | [] => 0
  | a :: l => (if f a then 1 else 0) + 2 * pack l f
def K44 (n : Nat) (M : List Nat) : Prop :=
  ∀ i1 i2 i3 i4 : Nat, i1 < M.length -> i2 < M.length ->
    i3 < M.length -> i4 < M.length ->
    i1 ≠ i2 -> i1 ≠ i3 -> i1 ≠ i4 -> i2 ≠ i3 -> i2 ≠ i4 -> i3 ≠ i4 ->
    ka n (M.getD i1 0 &&& M.getD i2 0 &&& M.getD i3 0 &&& M.getD i4 0) ≤ 3
def weight (n : Nat) (M : List Nat) : Nat := (M.map (ka n)).sum

theorem ind_le_one (b : Bool) : (if b then 1 else 0) ≤ 1 := by
  cases b <;> simp
theorem tb_add_two_mul_zero (b t : Nat) (hb : b ≤ 1) :
    Nat.testBit (b + 2 * t) 0 = decide (b = 1) := by
  rw [Nat.testBit_zero]
  simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : b < 2)]
theorem tb_add_two_mul_succ (b t i : Nat) (hb : b ≤ 1) :
    Nat.testBit (b + 2 * t) (i + 1) = Nat.testBit t i := by
  rw [Nat.testBit_succ, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
  simp [Nat.div_eq_of_lt (by omega : b < 2)]
theorem tb_pack_getD (l : List Nat) (f : Nat -> Bool) (i : Nat)
    (hi : i < l.length) :
    Nat.testBit (pack l f) i = f (l.getD i 0) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    cases i with
    | zero =>
      show Nat.testBit ((if f a then 1 else 0) + 2 * pack l f) 0 = f a
      rw [tb_add_two_mul_zero _ _ (ind_le_one (f a))]
      cases f a <;> simp
    | succ i =>
      show Nat.testBit ((if f a then 1 else 0) + 2 * pack l f) (i + 1)
        = f (l.getD i 0)
      rw [tb_add_two_mul_succ _ _ _ (ind_le_one (f a))]
      exact ih i (by simpa using hi)
theorem ka_eq_sum_range (n y : Nat) :
    ka n y = ((List.range n).map fun j =>
      if Nat.testBit y j then 1 else 0).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show ka n y + (if Nat.testBit y n then 1 else 0) = _
    rw [ih, List.range_succ, List.map_append, List.sum_append]
    simp
theorem sum_range_succ' (n : Nat) (g : Nat -> Nat) :
    ((List.range (n + 1)).map g).sum
      = g 0 + ((List.range n).map fun i => g (i + 1)).sum := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    have e1 : ((List.range (n + 2)).map g).sum
        = ((List.range (n + 1)).map g).sum + g (n + 1) := by
      rw [show n + 2 = (n + 1) + 1 from rfl, List.range_succ,
        List.map_append, List.sum_append]
      simp
    have e2 : ((List.range (n + 1)).map fun i => g (i + 1)).sum
        = ((List.range n).map fun i => g (i + 1)).sum + g (n + 1) := by
      rw [List.range_succ, List.map_append, List.sum_append]; simp
    rw [e1, e2, ih]; omega
theorem sum_map_getD (l : List Nat) (f : Nat -> Nat) :
    ((List.range l.length).map fun i => f (l.getD i 0)).sum
      = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.length_cons]
    rw [sum_range_succ']
    simp only [List.getD_cons_zero, List.map_cons, List.sum_cons]
    rw [← ih]
    congr 1
theorem ka_pack (l : List Nat) (f : Nat -> Bool) :
    ka l.length (pack l f) = (l.map fun a => if f a then 1 else 0).sum := by
  rw [ka_eq_sum_range, ← sum_map_getD l (fun a => if f a then 1 else 0)]
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  rw [tb_pack_getD l f i hi]
theorem ka_filter_length (n y : Nat) :
    ((List.range n).filter (Nat.testBit y)).length = ka n y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show ((List.range (n + 1)).filter (Nat.testBit y)).length
      = ka n y + (if Nat.testBit y n then 1 else 0)
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    cases h : Nat.testBit y n <;> simp [h]
theorem exists_four_of_ka_ge {n y : Nat} (h : 4 ≤ ka n y) :
    ∃ i1 i2 i3 i4 : Nat, i1 < n ∧ i2 < n ∧ i3 < n ∧ i4 < n ∧
      Nat.testBit y i1 = true ∧ Nat.testBit y i2 = true ∧
      Nat.testBit y i3 = true ∧ Nat.testBit y i4 = true ∧
      i1 ≠ i2 ∧ i1 ≠ i3 ∧ i1 ≠ i4 ∧ i2 ≠ i3 ∧ i2 ≠ i4 ∧ i3 ≠ i4 := by
  have hlen : 4 ≤ ((List.range n).filter (Nat.testBit y)).length := by
    rw [ka_filter_length]; exact h
  have hnodup : ((List.range n).filter (Nat.testBit y)).Nodup :=
    List.nodup_range.filter _
  match hl : (List.range n).filter (Nat.testBit y) with
  | [] => simp [hl] at hlen
  | [i1] => simp [hl] at hlen
  | [i1, i2] => simp [hl] at hlen
  | [i1, i2, i3] => simp [hl] at hlen
  | i1 :: i2 :: i3 :: i4 :: rest =>
    have hmem : ∀ i ∈ i1 :: i2 :: i3 :: i4 :: rest,
        i < n ∧ Nat.testBit y i = true := by
      intro i hi
      have : i ∈ (List.range n).filter (Nat.testBit y) := by
        rw [hl]; exact hi
      rw [List.mem_filter, List.mem_range] at this
      exact this
    rw [hl] at hnodup
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnodup
    obtain ⟨⟨h12, h13, h14, -⟩, ⟨h23, h24, -⟩, ⟨h34, -⟩, -⟩ := hnodup
    exact ⟨i1, i2, i3, i4,
      (hmem i1 (by simp)).1, (hmem i2 (by simp)).1,
      (hmem i3 (by simp)).1, (hmem i4 (by simp)).1,
      (hmem i1 (by simp)).2, (hmem i2 (by simp)).2,
      (hmem i3 (by simp)).2, (hmem i4 (by simp)).2,
      h12, h13, h14, h23, h24, h34⟩
theorem getD_map_of_lt (f : Nat -> Nat) (l : List Nat) (i : Nat)
    (hi : i < l.length) : (l.map f).getD i 0 = f (l.getD i 0) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hi]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
theorem getD_range {n k : Nat} (hk : k < n) :
    (List.range n).getD k 0 = k := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_range hk]; simp
-- ===== END COPIED segment =====

def ent (A : Fin 14 -> Fin 14 -> Bool) (i j : Nat) : Bool :=
  if hi : i < 14 then
    if hj : j < 14 then A ⟨i, hi⟩ ⟨j, hj⟩ else false
  else false
def masksOf (A : Fin 14 -> Fin 14 -> Bool) : List Nat :=
  (List.range 14).map fun i => pack (List.range 14) (ent A i)

theorem ent_of_lt {A : Fin 14 -> Fin 14 -> Bool} {i j : Nat}
    (hi : i < 14) (hj : j < 14) : ent A i j = A ⟨i, hi⟩ ⟨j, hj⟩ := by
  simp [ent, hi, hj]
theorem getD_masksOf {A : Fin 14 -> Fin 14 -> Bool} {i : Nat}
    (hi : i < 14) :
    (masksOf A).getD i 0 = pack (List.range 14) (ent A i) := by
  unfold masksOf
  rw [getD_map_of_lt _ _ _ (by simpa using hi), getD_range hi]
theorem bit_masksOf {A : Fin 14 -> Fin 14 -> Bool} {i j : Nat}
    (hi : i < 14) (hj : j < 14) :
    Nat.testBit ((masksOf A).getD i 0) j = A ⟨i, hi⟩ ⟨j, hj⟩ := by
  rw [getD_masksOf hi, tb_pack_getD _ _ _ (by simpa using hj),
    getD_range hj, ent_of_lt hi hj]
theorem card_four {a b c d : Fin 14} (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({a, b, c, d} : Finset (Fin 14)).card = 4 := by
  simp [Finset.card_insert_of_notMem, hab, hac, had, hbc, hbd, hcd]

theorem k44_masksOf {A : Fin 14 -> Fin 14 -> Bool}
    (hA : ¬ HasAllOnes 4 A) : K44 14 (masksOf A) := by
  intro i1 i2 i3 i4 h1 h2 h3 h4 d12 d13 d14 d23 d24 d34
  simp only [masksOf, List.length_map, List.length_range] at h1 h2 h3 h4
  by_cases hle : ka 14 ((masksOf A).getD i1 0 &&& (masksOf A).getD i2 0
      &&& (masksOf A).getD i3 0 &&& (masksOf A).getD i4 0) ≤ 3
  · exact hle
  exfalso
  have hka4 : 4 ≤ ka 14 ((masksOf A).getD i1 0 &&& (masksOf A).getD i2 0
      &&& (masksOf A).getD i3 0 &&& (masksOf A).getD i4 0) := by omega
  obtain ⟨e, f, g, h, he, hf, hg, hh, be, bf, bg, bh,
    d1, d2, d3, d4, d5, d6⟩ := exists_four_of_ka_ge hka4
  -- entry i j = true for each row i and extracted column j
  have entry : ∀ i j : Nat, i < 14 -> j < 14 ->
      Nat.testBit ((masksOf A).getD i1 0 &&& (masksOf A).getD i2 0
        &&& (masksOf A).getD i3 0 &&& (masksOf A).getD i4 0) j = true ->
      i = i1 ∨ i = i2 ∨ i = i3 ∨ i = i4 ->
      ∃ hi : i < 14, ∃ hj : j < 14, A ⟨i, hi⟩ ⟨j, hj⟩ = true := by
    intro i j hi hj hbit hrow
    rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_and] at hbit
    simp only [Bool.and_eq_true] at hbit
    obtain ⟨⟨⟨b1, b2⟩, b3⟩, b4⟩ := hbit
    refine ⟨hi, hj, ?_⟩
    rcases hrow with rfl | rfl | rfl | rfl
    · rwa [bit_masksOf hi hj] at b1
    · rwa [bit_masksOf hi hj] at b2
    · rwa [bit_masksOf hi hj] at b3
    · rwa [bit_masksOf hi hj] at b4
  apply hA
  refine ⟨{⟨i1, h1⟩, ⟨i2, h2⟩, ⟨i3, h3⟩, ⟨i4, h4⟩},
    {⟨e, he⟩, ⟨f, hf⟩, ⟨g, hg⟩, ⟨h, hh⟩},
    card_four (fun hh => d12 (congrArg Fin.val hh))
      (fun hh => d13 (congrArg Fin.val hh))
      (fun hh => d14 (congrArg Fin.val hh))
      (fun hh => d23 (congrArg Fin.val hh))
      (fun hh => d24 (congrArg Fin.val hh))
      (fun hh => d34 (congrArg Fin.val hh)),
    card_four (fun hh => d1 (congrArg Fin.val hh))
      (fun hh => d2 (congrArg Fin.val hh))
      (fun hh => d3 (congrArg Fin.val hh))
      (fun hh => d4 (congrArg Fin.val hh))
      (fun hh => d5 (congrArg Fin.val hh))
      (fun hh => d6 (congrArg Fin.val hh)), ?_⟩
  intro r hr c hc
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr hc
  have hrow : r.val = i1 ∨ r.val = i2 ∨ r.val = i3 ∨ r.val = i4 := by
    rcases hr with rfl | rfl | rfl | rfl <;> simp
  have hbit : Nat.testBit ((masksOf A).getD i1 0
        &&& (masksOf A).getD i2 0 &&& (masksOf A).getD i3 0
        &&& (masksOf A).getD i4 0) c.val = true := by
    rcases hc with rfl | rfl | rfl | rfl <;> assumption
  obtain ⟨hi, hj, htrue⟩ := entry r.val c.val r.isLt c.isLt hbit hrow
  exact htrue

theorem sum_range_list (f : Nat -> Nat) (n : Nat) :
    (∑ i ∈ Finset.range n, f i) = ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, List.range_succ, List.map_append,
      List.sum_append]
    simp [add_comm]

theorem weight_masksOf (A : Fin 14 -> Fin 14 -> Bool) :
    weight 14 (masksOf A) = ones A := by
  have hw : weight 14 (masksOf A)
      = ((List.range 14).map fun i =>
          ((List.range 14).map fun j =>
            if ent A i j then 1 else 0).sum).sum := by
    unfold weight masksOf
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro i _
    exact ka_pack (List.range 14) (ent A i)
  have ho : ones A
      = ((List.range 14).map fun i =>
          ((List.range 14).map fun j =>
            if ent A i j then 1 else 0).sum).sum := by
    unfold ones
    rw [Finset.card_filter, Fintype.sum_prod_type]
    calc (∑ i : Fin 14, ∑ j : Fin 14, if A i j then 1 else 0)
        = ∑ i : Fin 14, ∑ j ∈ Finset.range 14,
            if ent A i.val j then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro i _
          rw [← Fin.sum_univ_eq_sum_range
            (fun j => if ent A i.val j then 1 else 0) 14]
          apply Finset.sum_congr rfl
          intro j _
          rw [ent_of_lt i.isLt j.isLt]
      _ = ∑ i ∈ Finset.range 14, ∑ j ∈ Finset.range 14,
            if ent A i j then 1 else 0 :=
          Fin.sum_univ_eq_sum_range
            (fun i => ∑ j ∈ Finset.range 14,
              if ent A i j then 1 else 0) 14
      _ = ((List.range 14).map fun i =>
            ((List.range 14).map fun j =>
              if ent A i j then 1 else 0).sum).sum := by
          rw [sum_range_list]
          congr 1
  rw [hw, ho]

theorem upper_14_4_129_of_mask
    (hmask : ∀ L : List Nat, L.length = 14 -> K44 14 L ->
      weight 14 L ≤ 129) :
    UpperBound 14 4 129 := by
  intro A hA
  have h := hmask (masksOf A) (by simp [masksOf]) (k44_masksOf hA)
  rwa [weight_masksOf] at h

end Hs89
