module

public import LeapsInBounds.Proofs.BookRamseyRooted.Codes
public import LeapsInBounds.Proofs.BookRamseyRooted.Counting

@[expose] public section

/-! The averaging argument. A block is a quadratic polynomial in the numbers of
outside vertices of each kind around an embedded type `sig`. If every block has
a nonnegative total, then the value summed over all ordered 5-tuples is
nonnegative; so it cannot be bounded above by something of negative total. -/

open Finset

namespace LeapsInBounds.Proofs.BookRamseyRooted

structure Poly where
  q0 : ℤ
  q1 : ℕ → ℤ
  q2 : ℕ → ℕ → ℤ

structure Block where
  t : ℕ
  sig : ℕ
  P : Poly

variable {V : Type*} [Fintype V] [DecidableEq V] (c : V → Bool) (adj : V → V → Bool)

def Poly.val (P : Poly) {t : ℕ} (ψ : Fin t → V) : ℤ :=
  P.q0 + (∑ w ∈ out ψ, P.q1 (blk c adj ψ w)) +
    ∑ w ∈ out ψ, ∑ w' ∈ (out ψ).erase w, P.q2 (blk c adj ψ w) (blk c adj ψ w')

def Block.total (B : Block) : ℤ :=
  ∑ ψ ∈ inj V B.t, if code c adj B.t ψ = B.sig then B.P.val c adj ψ else 0

def phis : (t : ℕ) → List (Fin t → Fin 5)
  | 0 => [fun i => i.elim0]
  | t + 1 => (phis t).flatMap fun φ =>
      ((List.finRange 5).filter fun a => decide (∀ j, φ j ≠ a)).map fun a =>
        (Fin.snoc φ a : Fin (t + 1) → Fin 5)

theorem mem_phis : ∀ {t : ℕ} {φ : Fin t → Fin 5}, φ ∈ phis t ↔ Function.Injective φ := by
  intro t
  induction t with
  | zero =>
    intro φ
    refine ⟨fun _ a => a.elim0, fun _ => ?_⟩
    rw [phis, List.mem_singleton]
    funext i
    exact i.elim0
  | succ t ih =>
    intro φ
    simp only [phis, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq]
    constructor
    · rintro ⟨ψ, hψ, a, ha, rfl⟩
      refine Fin.snoc_injective_of_injective (ih.mp hψ) ?_
      rintro ⟨j, hj⟩
      exact ha j hj
    · intro h
      refine ⟨Fin.init φ, ih.mpr (fun a b e => Fin.castSucc_injective _ (h e)),
        φ (Fin.last t), fun j e => (Fin.castSucc_lt_last j).ne (h e), Fin.snoc_init_self φ⟩

theorem nodup_phis (t : ℕ) : (phis t).Nodup := by
  induction t with
  | zero => simp [phis]
  | succ t ih =>
    rw [phis, List.nodup_flatMap]
    constructor
    · intro φ _
      refine ((List.nodup_finRange 5).filter _).map fun a b e => ?_
      have := congrFun e (Fin.last t)
      simpa using this
    · refine ih.imp fun {φ ψ} ne => ?_
      rw [Function.onFun, List.disjoint_left]
      intro x hx hy
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨b, _, e⟩ := List.mem_map.mp hy
      have := congrArg Fin.init e
      simp only [Fin.init_snoc] at this
      exact ne this.symm

theorem length_phis_pos {t : ℕ} (h : t ≤ 5) : 0 < (phis t).length :=
  List.length_pos_of_mem (mem_phis.mpr (Fin.castLE_injective h))

def alpha0 (M t : ℕ) : ℤ := 60 * (M.descFactorial t : ℤ)
def alpha1 (M t : ℕ) : ℤ := ((60 / (5 - t) : ℕ) : ℤ) * (M.descFactorial (t + 1) : ℤ)
def alpha2 (M t : ℕ) : ℤ := ((60 / ((5 - t) * (4 - t)) : ℕ) : ℤ) * (M.descFactorial (t + 2) : ℤ)

/-- The bits of vertex `a` over the positions `φ`, read off the code `H` of a 5-tuple. -/
def extH (t : ℕ) (φ : Fin t → Fin 5) (a : Fin 5) (H : ℕ) : ℕ :=
  fromBits (List.ofFn (fun j : Fin t => H.testBit (pos a (φ j))) ++ [H.testBit (pos a a)])

def Block.value (M : ℕ) (B : Block) (H : ℕ) : ℤ :=
  ((phis B.t).map fun φ =>
    if sub B.t (fun i => φ i) H = B.sig then
      alpha0 M B.t * B.P.q0
        + alpha1 M B.t * (∑ a ∈ out φ, B.P.q1 (extH B.t φ a H))
        + alpha2 M B.t * (∑ a ∈ out φ, ∑ b ∈ (out φ).erase a,
            B.P.q2 (extH B.t φ a H) (extH B.t φ b H))
    else 0).sum

def value (M : ℕ) (Bs : List Block) (H : ℕ) : ℤ := (Bs.map fun B => B.value M H).sum

/-- The same value written with the tuple itself. -/
def Block.valueF (M : ℕ) (B : Block) (g : Fin 5 → V) : ℤ :=
  ((phis B.t).map fun φ =>
    if code c adj B.t (g ∘ φ) = B.sig then
      alpha0 M B.t * B.P.q0
        + alpha1 M B.t * (∑ a ∈ out φ, B.P.q1 (blk c adj (g ∘ φ) (g a)))
        + alpha2 M B.t * (∑ a ∈ out φ, ∑ b ∈ (out φ).erase a,
            B.P.q2 (blk c adj (g ∘ φ) (g a)) (blk c adj (g ∘ φ) (g b)))
    else 0).sum

variable (hsym : ∀ x y, adj x y = adj y x)
include hsym

theorem extH_code (g : Fin 5 → V) {t : ℕ} (φ : Fin t → Fin 5) (a : Fin 5) (ha : a ∈ out φ) :
    extH t φ a (code c adj 5 g) = blk c adj (g ∘ φ) (g a) := by
  rw [mem_out] at ha
  have e : (fun j : Fin t => (code c adj 5 g).testBit (pos a (φ j)))
      = fun j => adj (g a) ((g ∘ φ) j) := by
    funext j
    rw [testBit_code c adj hsym 5 g, ite_eq_right (Ne.symm (ha j))]
    rfl
  have s : (code c adj 5 g).testBit (pos a a) = !c (g a) := by
    rw [testBit_code c adj hsym 5 g, ite_eq_left rfl]
  rw [extH, e, s, blk]

theorem value_code (M : ℕ) (B : Block) (g : Fin 5 → V) :
    B.value M (code c adj 5 g) = B.valueF c adj M g := by
  unfold Block.value Block.valueF
  congr 1
  refine List.map_congr_left fun φ hφ => ?_
  have s : sub B.t (fun i => φ i) (code c adj 5 g) = code c adj B.t (g ∘ φ) :=
    sub_code c adj hsym g B.t _ (mem_phis.mp hφ)
  have e : ∀ a ∈ out φ, extH B.t φ a (code c adj 5 g) = blk c adj (g ∘ φ) (g a) :=
    fun a ha => extH_code c adj hsym g φ a ha
  rw [s]
  refine if_congr Iff.rfl ?_ rfl
  congr 1
  · congr 2
    exact sum_congr rfl fun a ha => by rw [e a ha]
  · congr 1
    refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
    rw [e a ha, e b (mem_of_mem_erase hb)]

omit hsym

theorem out_comp (σ : Equiv.Perm (Fin 5)) {t : ℕ} (φ : Fin t → Fin 5) :
    out (σ ∘ φ) = (out φ).map σ.toEmbedding := by
  ext a
  rw [mem_map_equiv, mem_out, mem_out]
  refine forall_congr' fun i => not_congr ?_
  exact ⟨fun h => by rw [← h]; simp, fun h => by simp [h]⟩

theorem valueF_perm (M : ℕ) (B : Block) (g : Fin 5 → V) (σ : Equiv.Perm (Fin 5)) :
    B.valueF c adj M (g ∘ σ) = B.valueF c adj M g := by
  unfold Block.valueF
  have p : ((phis B.t).map fun φ => σ ∘ φ).Perm (phis B.t) := by
    refine (List.perm_ext_iff_of_nodup ((nodup_phis _).map fun a b h => ?_) (nodup_phis _)).mpr
      fun φ => ?_
    · funext i
      exact σ.injective (congrFun h i)
    · rw [List.mem_map, mem_phis]
      constructor
      · rintro ⟨ψ, hψ, rfl⟩
        exact σ.injective.comp (mem_phis.mp hψ)
      · intro h
        refine ⟨σ.symm ∘ φ, mem_phis.mpr (σ.symm.injective.comp h), ?_⟩
        funext i
        simp
  symm
  rw [← (p.map _).sum_eq, List.map_map]
  symm
  congr 1
  refine List.map_congr_left fun φ _ => ?_
  simp only [Function.comp_apply, out_comp, sum_map, Equiv.coe_toEmbedding]
  refine if_congr Iff.rfl ?_ rfl
  congr 1
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rw [← Equiv.coe_toEmbedding, ← map_erase, sum_map]
  rfl

theorem sum_valueF_phi (B : Block) (ht : B.t ≤ 4)
    (hq : B.t ≤ 3 ∨ ∀ e e', B.P.q2 e e' = 0) (φ : Fin B.t → Fin 5) (hφ : Function.Injective φ) :
    (∑ g ∈ inj V 5,
      if code c adj B.t (g ∘ φ) = B.sig then
        alpha0 (Fintype.card V) B.t * B.P.q0
          + alpha1 (Fintype.card V) B.t * (∑ a ∈ out φ, B.P.q1 (blk c adj (g ∘ φ) (g a)))
          + alpha2 (Fintype.card V) B.t * (∑ a ∈ out φ, ∑ b ∈ (out φ).erase a,
              B.P.q2 (blk c adj (g ∘ φ) (g a)) (blk c adj (g ∘ φ) (g b)))
      else 0)
      = 60 * ((Fintype.card V).descFactorial 5 : ℤ) * B.total c adj := by
  obtain ⟨t, sig, P⟩ := B
  dsimp only at ht hq φ hφ ⊢
  set M := Fintype.card V with hM
  set D : ℤ := 60 * (M.descFactorial 5 : ℤ) with hD
  have cardo : (out φ).card = 5 - t := by rw [card_out hφ, Fintype.card_fin]
  -- the three parts
  have p0 : (∑ g ∈ inj V 5, if code c adj t (g ∘ φ) = sig then alpha0 M t * P.q0 else 0)
      = D * ∑ ψ ∈ inj V t, if code c adj t ψ = sig then P.q0 else 0 := by
    rw [sum_inj_comp φ hφ (fun h => if code c adj t h = sig then alpha0 M t * P.q0 else 0),
      mul_sum, mul_sum]
    refine sum_congr rfl fun ψ _ => ?_
    split
    · rw [hD, alpha0, ← hM,
        ← Nat.descFactorial_mul_descFactorial (n := M) (show t ≤ 5 by omega)]
      push_cast
      ring
    · simp
  have p1 : (∑ g ∈ inj V 5, if code c adj t (g ∘ φ) = sig then
        alpha1 M t * (∑ a ∈ out φ, P.q1 (blk c adj (g ∘ φ) (g a))) else 0)
      = D * ∑ ψ ∈ inj V t, if code c adj t ψ = sig then
          ∑ w ∈ out ψ, P.q1 (blk c adj ψ w) else 0 := by
    let G : (Fin (t + 1) → V) → ℤ := fun h =>
      if code c adj t (Fin.init h) = sig then P.q1 (blk c adj (Fin.init h) (h (Fin.last t))) else 0
    have one : ∀ g : Fin 5 → V, (if code c adj t (g ∘ φ) = sig then
          alpha1 M t * (∑ a ∈ out φ, P.q1 (blk c adj (g ∘ φ) (g a))) else 0)
        = alpha1 M t * ∑ a ∈ out φ, G (g ∘ (Fin.snoc φ a : Fin (t + 1) → Fin 5)) := by
      intro g
      have e : ∀ a, G (g ∘ (Fin.snoc φ a : Fin (t + 1) → Fin 5))
          = if code c adj t (g ∘ φ) = sig then P.q1 (blk c adj (g ∘ φ) (g a)) else 0 := by
        intro a
        simp only [G, Fin.comp_snoc, Fin.init_snoc, Fin.snoc_last]
      simp only [e]
      split <;> simp
    rw [sum_congr rfl fun g _ => one g, ← mul_sum, sum_comm]
    have each : ∀ a ∈ out φ, ∑ g ∈ inj V 5, G (g ∘ (Fin.snoc φ a : Fin (t + 1) → Fin 5))
        = ((M - (t + 1)).descFactorial (5 - (t + 1)) : ℤ) * ∑ h ∈ inj V (t + 1), G h := by
      intro a ha
      refine sum_inj_comp _ ?_ G
      refine Fin.snoc_injective_of_injective hφ ?_
      rintro ⟨j, hj⟩
      exact (mem_out.mp ha) j hj
    have split : ∑ h ∈ inj V (t + 1), G h
        = ∑ ψ ∈ inj V t, if code c adj t ψ = sig then
            ∑ w ∈ out ψ, P.q1 (blk c adj ψ w) else 0 := by
      rw [sum_inj_succ]
      refine sum_congr rfl fun ψ _ => ?_
      simp only [G, Fin.init_snoc, Fin.snoc_last]
      split <;> simp
    rw [sum_congr rfl each, sum_const, cardo, nsmul_eq_mul, split, ← mul_assoc, ← mul_assoc]
    congr 1
    have d : 60 / (5 - t) * (5 - t) = 60 := by
      interval_cases t <;> rfl
    rw [hD, alpha1, ← Nat.descFactorial_mul_descFactorial (n := M) (show t + 1 ≤ 5 by omega)]
    have d' : (((60 / (5 - t) : ℕ)) : ℤ) * ((5 - t : ℕ) : ℤ) = 60 := by exact_mod_cast d
    rw [Nat.cast_mul]
    generalize ((60 / (5 - t) : ℕ) : ℤ) = q at d' ⊢
    generalize ((5 - t : ℕ) : ℤ) = s at d' ⊢
    rw [← d']
    ring
  have p2 : (∑ g ∈ inj V 5, if code c adj t (g ∘ φ) = sig then
        alpha2 M t * (∑ a ∈ out φ, ∑ b ∈ (out φ).erase a,
          P.q2 (blk c adj (g ∘ φ) (g a)) (blk c adj (g ∘ φ) (g b))) else 0)
      = D * ∑ ψ ∈ inj V t, if code c adj t ψ = sig then
          ∑ w ∈ out ψ, ∑ w' ∈ (out ψ).erase w,
            P.q2 (blk c adj ψ w) (blk c adj ψ w') else 0 := by
    rcases hq with ht3 | hz
    swap
    · simp [hz]
    let G : (Fin (t + 2) → V) → ℤ := fun h =>
      if code c adj t (Fin.init (Fin.init h)) = sig then
        P.q2 (blk c adj (Fin.init (Fin.init h)) (Fin.init h (Fin.last t)))
          (blk c adj (Fin.init (Fin.init h)) (h (Fin.last (t + 1))))
      else 0
    let π : Fin 5 → Fin 5 → Fin (t + 2) → Fin 5 := fun a b =>
      Fin.snoc (Fin.snoc φ a : Fin (t + 1) → Fin 5) b
    have one : ∀ g : Fin 5 → V, (if code c adj t (g ∘ φ) = sig then
          alpha2 M t * (∑ a ∈ out φ, ∑ b ∈ (out φ).erase a,
            P.q2 (blk c adj (g ∘ φ) (g a)) (blk c adj (g ∘ φ) (g b))) else 0)
        = alpha2 M t * ∑ a ∈ out φ, ∑ b ∈ (out φ).erase a, G (g ∘ π a b) := by
      intro g
      have e : ∀ a b, G (g ∘ π a b) = if code c adj t (g ∘ φ) = sig then
          P.q2 (blk c adj (g ∘ φ) (g a)) (blk c adj (g ∘ φ) (g b)) else 0 := by
        intro a b
        simp only [G, π, Fin.comp_snoc, Fin.init_snoc, Fin.snoc_last]
      simp only [e]
      split <;> simp
    rw [sum_congr rfl fun g _ => one g, ← mul_sum, sum_comm]
    have each : ∀ a ∈ out φ, ∀ b ∈ (out φ).erase a, ∑ g ∈ inj V 5, G (g ∘ π a b)
        = ((M - (t + 2)).descFactorial (5 - (t + 2)) : ℤ) * ∑ h ∈ inj V (t + 2), G h := by
      intro a ha b hb
      refine sum_inj_comp _ ?_ G
      have ia : Function.Injective (Fin.snoc φ a : Fin (t + 1) → Fin 5) := by
        refine Fin.snoc_injective_of_injective hφ ?_
        rintro ⟨j, hj⟩
        exact (mem_out.mp ha) j hj
      refine Fin.snoc_injective_of_injective ia ?_
      rintro ⟨j, hj⟩
      cases j using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last] at hj
        exact (mem_erase.mp hb).1 hj.symm
      | cast j =>
        rw [Fin.snoc_castSucc] at hj
        exact (mem_out.mp (mem_erase.mp hb).2) j hj
    have each' : ∀ a ∈ out φ, ∑ g ∈ inj V 5, ∑ b ∈ (out φ).erase a, G (g ∘ π a b)
        = ((4 - t : ℕ) : ℤ) *
            (((M - (t + 2)).descFactorial (5 - (t + 2)) : ℤ) * ∑ h ∈ inj V (t + 2), G h) := by
      intro a ha
      rw [sum_comm, sum_congr rfl (each a ha), sum_const, card_erase_of_mem ha, cardo,
        nsmul_eq_mul, show 5 - t - 1 = 4 - t by omega]
    have split : ∑ h ∈ inj V (t + 2), G h
        = ∑ ψ ∈ inj V t, if code c adj t ψ = sig then
            ∑ w ∈ out ψ, ∑ w' ∈ (out ψ).erase w,
              P.q2 (blk c adj ψ w) (blk c adj ψ w') else 0 := by
      rw [sum_inj_succ, sum_inj_succ]
      refine sum_congr rfl fun ψ hψ => ?_
      have o : ∀ w ∈ out ψ, out (Fin.snoc ψ w : Fin (t + 1) → V) = (out ψ).erase w := by
        intro w _
        ext x
        rw [mem_erase, mem_out, mem_out]
        constructor
        · intro h
          refine ⟨fun e => h (Fin.last t) (by simp [e]), fun i e => h i.castSucc (by simpa using e)⟩
        · rintro ⟨ne, h⟩ i
          cases i using Fin.lastCases with
          | last => simpa using Ne.symm ne
          | cast i => simpa using h i
      have G' : ∀ w w', G (Fin.snoc (Fin.snoc ψ w : Fin (t + 1) → V) w')
          = if code c adj t ψ = sig then P.q2 (blk c adj ψ w) (blk c adj ψ w') else 0 := by
        intro w w'
        simp only [G, Fin.init_snoc, Fin.snoc_last]
      simp only [G']
      split
      · exact sum_congr rfl fun w hw => by rw [o w hw]
      · simp
    rw [sum_congr rfl each', sum_const, cardo, nsmul_eq_mul, split, ← mul_assoc, ← mul_assoc,
      ← mul_assoc]
    congr 1
    have d : 60 / ((5 - t) * (4 - t)) * ((5 - t) * (4 - t)) = 60 := by
      interval_cases t <;> rfl
    rw [hD, alpha2, ← Nat.descFactorial_mul_descFactorial (n := M) (show t + 2 ≤ 5 by omega)]
    have d' : (((60 / ((5 - t) * (4 - t)) : ℕ)) : ℤ) * (((5 - t : ℕ) : ℤ) * ((4 - t : ℕ) : ℤ))
        = 60 := by exact_mod_cast d
    rw [Nat.cast_mul]
    generalize ((60 / ((5 - t) * (4 - t)) : ℕ) : ℤ) = q at d' ⊢
    generalize ((5 - t : ℕ) : ℤ) = s at d' ⊢
    generalize ((4 - t : ℕ) : ℤ) = s' at d' ⊢
    rw [← d']
    ring
  have all : ∀ g : Fin 5 → V, (if code c adj t (g ∘ φ) = sig then
        alpha0 M t * P.q0
          + alpha1 M t * (∑ a ∈ out φ, P.q1 (blk c adj (g ∘ φ) (g a)))
          + alpha2 M t * (∑ a ∈ out φ, ∑ b ∈ (out φ).erase a,
              P.q2 (blk c adj (g ∘ φ) (g a)) (blk c adj (g ∘ φ) (g b)))
      else 0)
      = (if code c adj t (g ∘ φ) = sig then alpha0 M t * P.q0 else 0)
        + (if code c adj t (g ∘ φ) = sig then
            alpha1 M t * (∑ a ∈ out φ, P.q1 (blk c adj (g ∘ φ) (g a))) else 0)
        + (if code c adj t (g ∘ φ) = sig then
            alpha2 M t * (∑ a ∈ out φ, ∑ b ∈ (out φ).erase a,
              P.q2 (blk c adj (g ∘ φ) (g a)) (blk c adj (g ∘ φ) (g b))) else 0) := by
    intro g
    split <;> simp
  rw [sum_congr rfl fun g _ => all g, sum_add_distrib, sum_add_distrib, p0, p1, p2,
    ← mul_add, ← mul_add, ← sum_add_distrib, ← sum_add_distrib, Block.total]
  congr 1
  refine sum_congr rfl fun ψ _ => ?_
  dsimp only
  split
  · rfl
  · simp

theorem sum_list_comm {α β : Type*} (s : Finset α) (l : List β) (f : α → β → ℤ) :
    ∑ a ∈ s, (l.map (f a)).sum = (l.map fun b => ∑ a ∈ s, f a b).sum := by
  induction l with
  | nil => simp
  | cons b l ih => simp [sum_add_distrib, ih]

theorem sum_valueF (B : Block) (ht : B.t ≤ 4) (hq : B.t ≤ 3 ∨ ∀ e e', B.P.q2 e e' = 0) :
    ∑ g ∈ inj V 5, B.valueF c adj (Fintype.card V) g
      = (phis B.t).length * (60 * ((Fintype.card V).descFactorial 5 : ℤ) * B.total c adj) := by
  unfold Block.valueF
  rw [sum_list_comm, List.map_congr_left (g := fun _ =>
    60 * ((Fintype.card V).descFactorial 5 : ℤ) * B.total c adj)]
  · rw [List.map_const', List.sum_replicate, nsmul_eq_mul]
  · intro φ hφ
    exact sum_valueF_phi c adj B ht hq φ (mem_phis.mp hφ)

def redsH (H : ℕ) : ℕ := (univ.filter fun i : Fin 5 => H.testBit (pos i i) = false).card

include hsym

theorem redsH_code (g : Fin 5 → V) : redsH (code c adj 5 g) = reds c g := by
  unfold redsH reds
  congr 1
  refine filter_congr fun i _ => ?_
  rw [testBit_code c adj hsym 5 g, ite_eq_left rfl]
  simp

/-- The main argument: nonnegative blocks cannot have a value which is
everywhere at most `bnd` when `bnd` has a negative total. -/
theorem contradiction (Bs : List Block)
    (ht : ∀ B ∈ Bs, B.t ≤ 4 ∧ (B.t ≤ 3 ∨ ∀ e e', B.P.q2 e e' = 0))
    (nn : ∀ B ∈ Bs, 0 ≤ B.total c adj) (bnd : ℕ → ℤ)
    (le : ∀ g ∈ inj V 5, value (Fintype.card V) Bs (code c adj 5 g) ≤ bnd (redsH (code c adj 5 g)))
    (neg : cb ((univ.filter fun w => c w = true).card) (Fintype.card V) 5 bnd < 0) : False := by
  have lower : 0 ≤ ∑ g ∈ inj V 5, value (Fintype.card V) Bs (code c adj 5 g) := by
    unfold value
    rw [sum_list_comm]
    refine List.sum_nonneg fun x hx => ?_
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hx
    rw [sum_congr rfl fun g _ => value_code c adj hsym (Fintype.card V) B g,
      sum_valueF c adj B (ht B hB).1 (ht B hB).2]
    have := nn B hB
    positivity
  have upper : ∑ g ∈ inj V 5, value (Fintype.card V) Bs (code c adj 5 g)
      ≤ ∑ g ∈ inj V 5, bnd (reds c g) := by
    refine sum_le_sum fun g hg => ?_
    rw [← redsH_code c adj hsym g]
    exact le g hg
  rw [sum_reds] at upper
  omega

/-- The value of a tuple doesn't depend on the order of its vertices. -/
theorem value_perm (M : ℕ) (Bs : List Block) (g : Fin 5 → V) (σ : Equiv.Perm (Fin 5)) :
    value M Bs (code c adj 5 (g ∘ σ)) = value M Bs (code c adj 5 g) := by
  unfold value
  congr 1
  refine List.map_congr_left fun B _ => ?_
  rw [value_code c adj hsym, value_code c adj hsym, valueF_perm]

end LeapsInBounds.Proofs.BookRamseyRooted
