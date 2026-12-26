module

public import LeapsInBounds.Proofs.BookRamseyRooted.Codes

@[expose] public section

/-! Sums over ordered tuples of distinct vertices. -/

open Finset

namespace LeapsInBounds.Proofs.BookRamseyRooted

variable {V : Type*} [Fintype V] [DecidableEq V]

def inj (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) : Finset (Fin k → V) :=
  univ.filter Function.Injective

theorem mem_inj {k : ℕ} {f : Fin k → V} : f ∈ inj V k ↔ Function.Injective f := by
  simp [inj]

def out {k : ℕ} (f : Fin k → V) : Finset V := univ \ univ.image f

theorem mem_out {k : ℕ} {f : Fin k → V} {w : V} : w ∈ out f ↔ ∀ i, f i ≠ w := by
  simp [out]

theorem card_out {k : ℕ} {f : Fin k → V} (hf : Function.Injective f) :
    (out f).card = Fintype.card V - k := by
  rw [out, card_sdiff_of_subset (subset_univ _), card_image_of_injective _ hf]
  simp

theorem sum_inj_succ (k : ℕ) (G : (Fin (k + 1) → V) → ℤ) :
    ∑ g ∈ inj V (k + 1), G g = ∑ f ∈ inj V k, ∑ w ∈ out f, G (Fin.snoc f w) := by
  rw [sum_sigma']
  refine sum_nbij' (fun g => ⟨Fin.init g, g (Fin.last k)⟩) (fun p => Fin.snoc p.1 p.2)
    ?_ ?_ ?_ ?_ ?_
  · intro g hg
    rw [mem_inj] at hg
    rw [mem_sigma, mem_inj, mem_out]
    refine ⟨fun a b h => Fin.castSucc_injective _ (hg h), fun i h => ?_⟩
    exact (Fin.castSucc_lt_last i).ne (hg h)
  · rintro ⟨f, w⟩ h
    rw [mem_sigma, mem_inj, mem_out] at h
    rw [mem_inj]
    refine Fin.snoc_injective_of_injective h.1 ?_
    rintro ⟨i, hi⟩
    exact h.2 i hi
  · intro g _
    exact Fin.snoc_init_self g
  · rintro ⟨f, w⟩ _
    simp
  · intro g _
    rw [Fin.snoc_init_self]

theorem sum_inj_perm {k : ℕ} (σ : Equiv.Perm (Fin k)) (g : (Fin k → V) → ℤ) :
    ∑ f ∈ inj V k, g (f ∘ σ) = ∑ f ∈ inj V k, g f := by
  refine sum_nbij' (fun f => f ∘ σ) (fun f => f ∘ σ.symm) ?_ ?_ ?_ ?_ ?_
  · intro f hf
    rw [mem_inj] at hf ⊢
    exact hf.comp σ.injective
  · intro f hf
    rw [mem_inj] at hf ⊢
    exact hf.comp σ.symm.injective
  · intro f _
    funext i
    simp
  · intro f _
    funext i
    simp
  · intro f _
    rfl

theorem card_inj (k : ℕ) : (inj V k).card = (Fintype.card V).descFactorial k := by
  induction k with
  | zero =>
    rw [Nat.descFactorial_zero, card_eq_one]
    refine ⟨fun i => i.elim0, eq_singleton_iff_unique_mem.mpr ⟨?_, fun f _ => ?_⟩⟩
    · rw [mem_inj]; exact fun a => a.elim0
    · funext i; exact i.elim0
  | succ k ih =>
    have h := sum_inj_succ (V := V) k (fun _ => 1)
    have e : ∑ f ∈ inj V k, ∑ w ∈ out f, (1 : ℤ)
        = ((inj V k).card : ℤ) * ((Fintype.card V - k : ℕ) : ℤ) := by
      rw [sum_congr rfl (g := fun _ => ((Fintype.card V - k : ℕ) : ℤ))]
      · rw [sum_const, nsmul_eq_mul]
      · intro f hf
        rw [sum_const, card_out (mem_inj.mp hf), nsmul_eq_mul, mul_one]
    rw [e, sum_const, nsmul_eq_mul, mul_one] at h
    have h' : (inj V (k + 1)).card = (inj V k).card * (Fintype.card V - k) := by exact_mod_cast h
    rw [h', ih, Nat.descFactorial_succ, mul_comm]

/-- Every injective selection of positions sees each tuple equally often. -/
theorem sum_inj_comp {k u : ℕ} (π : Fin u → Fin k) (hπ : Function.Injective π)
    (g : (Fin u → V) → ℤ) :
    ∑ f ∈ inj V k, g (f ∘ π)
      = ((Fintype.card V - u).descFactorial (k - u) : ℤ) * ∑ h ∈ inj V u, g h := by
  have huk : u ≤ k := by simpa using Fintype.card_le_of_injective π hπ
  have maps : ∀ f ∈ inj V k, f ∘ π ∈ inj V u := fun f hf =>
    mem_inj.mpr ((mem_inj.mp hf).comp hπ)
  rcases Nat.lt_or_ge (Fintype.card V) u with small | big
  · have e1 : inj V u = ∅ := by
      rw [← card_eq_zero, card_inj, Nat.descFactorial_eq_zero_iff_lt]
      exact small
    have e2 : inj V k = ∅ := by
      rw [← card_eq_zero, card_inj, Nat.descFactorial_eq_zero_iff_lt]
      omega
    rw [e1, e2]
    simp
  · let F : (Fin u → V) → Finset (Fin k → V) := fun h => (inj V k).filter (fun f => f ∘ π = h)
    have same : ∀ h ∈ inj V u, ∀ h' ∈ inj V u, (F h).card = (F h').card := by
      intro h hh h' hh'
      obtain ⟨e, he⟩ := Equiv.Perm.exists_extending_pair h h' (mem_inj.mp hh) (mem_inj.mp hh')
      refine card_nbij' (fun f => e ∘ f) (fun f => e.symm ∘ f) ?_ ?_ ?_ ?_
      · intro f hf
        simp only [F, coe_filter, Set.mem_setOf_eq, mem_inj] at hf ⊢
        refine ⟨e.injective.comp hf.1, ?_⟩
        funext i
        have : f (π i) = h i := congrFun hf.2 i
        simp [this, he]
      · intro f hf
        simp only [F, coe_filter, Set.mem_setOf_eq, mem_inj] at hf ⊢
        refine ⟨e.symm.injective.comp hf.1, ?_⟩
        funext i
        have : f (π i) = h' i := congrFun hf.2 i
        simp [this, ← he]
      · intro f _
        funext i
        simp
      · intro f _
        funext i
        simp
    have total : ∑ h ∈ inj V u, (F h).card = (inj V k).card :=
      (card_eq_sum_card_fiberwise maps).symm
    have hne : (inj V u).Nonempty := by
      rw [← card_pos, card_inj, Nat.pos_iff_ne_zero, Ne, Nat.descFactorial_eq_zero_iff_lt]
      omega
    obtain ⟨h0, hh0⟩ := hne
    have each : ∀ h ∈ inj V u, (F h).card = (Fintype.card V - u).descFactorial (k - u) := by
      intro h hh
      rw [sum_congr rfl (fun h' hh' => same h' hh' h hh), sum_const, smul_eq_mul, card_inj,
        card_inj, ← Nat.descFactorial_mul_descFactorial (n := Fintype.card V) huk,
        mul_comm] at total
      refine Nat.eq_of_mul_eq_mul_right ?_ total
      rw [Nat.pos_iff_ne_zero, Ne, Nat.descFactorial_eq_zero_iff_lt]
      omega
    rw [← sum_fiberwise_of_maps_to maps, mul_sum]
    refine sum_congr rfl fun h hh => ?_
    rw [sum_congr rfl (g := fun _ => g h) (fun f hf => by rw [(mem_filter.mp hf).2]),
      sum_const, nsmul_eq_mul]
    congr 2
    exact each h hh

/-- Number of positions of `f` carrying a vertex of colour `true`. -/
def reds (c : V → Bool) {k : ℕ} (f : Fin k → V) : ℕ := (univ.filter fun i => c (f i) = true).card

/-- `cb a M k F` is the sum of `F (reds f)` over injective `k`-tuples when `a` of the `M`
vertices are red. -/
def cb (a M : ℤ) : ℕ → (ℕ → ℤ) → ℤ
  | 0, F => F 0
  | k + 1, F => cb a M k fun j => (a - j) * F (j + 1) + (M - a - (k - j)) * F j

theorem reds_snoc (c : V → Bool) {k : ℕ} (f : Fin k → V) (w : V) :
    reds c (Fin.snoc f w : Fin (k + 1) → V) = reds c f + if c w then 1 else 0 := by
  unfold reds
  rw [card_filter, card_filter, Fin.sum_univ_castSucc]
  simp

theorem card_filter_out (c : V → Bool) {k : ℕ} (f : Fin k → V) (hf : Function.Injective f) :
    ((out f).filter fun w => c w = true).card + reds c f = (univ.filter fun w => c w = true).card := by
  have e : reds c f = ((univ.image f).filter fun w => c w = true).card := by
    unfold reds
    rw [filter_image, card_image_of_injective _ hf]
  have d : (out f).filter (fun w => c w = true)
      = (univ.filter fun w => c w = true) \ (univ.image f).filter (fun w => c w = true) := by
    ext w
    simp only [out, mem_filter, mem_sdiff, mem_univ, true_and]
    tauto
  have s : (univ.image f).filter (fun w => c w = true) ⊆ univ.filter fun w => c w = true :=
    filter_subset_filter _ (subset_univ _)
  rw [e, d, card_sdiff_add_card_eq_card s]

theorem sum_reds (c : V → Bool) (k : ℕ) (F : ℕ → ℤ) :
    ∑ f ∈ inj V k, F (reds c f)
      = cb ((univ.filter fun w => c w = true).card) (Fintype.card V) k F := by
  induction k generalizing F with
  | zero =>
    have one : (inj V 0).card = 1 := by rw [card_inj, Nat.descFactorial_zero]
    have zero : ∀ f ∈ inj V 0, F (reds c f) = F 0 := fun f _ => by
      have : reds c f = 0 := by simp [reds]
      rw [this]
    rw [sum_congr rfl zero, sum_const, one, one_smul, cb]
  | succ k ih =>
    rw [sum_inj_succ, cb, ← ih]
    refine sum_congr rfl fun f hf => ?_
    have inj' := mem_inj.mp hf
    set a := (univ.filter fun w => c w = true).card with ha
    have h1 := card_filter_out c f inj'
    have h2 := card_filter_add_card_filter_not (s := out f) (fun w => c w = true)
    rw [card_out inj'] at h2
    have le : k ≤ Fintype.card V := by simpa using Fintype.card_le_of_injective f inj'
    have r : ∀ w ∈ out f, F (reds c (Fin.snoc f w : Fin (k + 1) → V))
        = if c w = true then F (reds c f + 1) else F (reds c f) := by
      intro w _
      rw [reds_snoc]
      split <;> simp_all
    rw [sum_congr rfl r, sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    congr 2
    · omega
    · omega

end LeapsInBounds.Proofs.BookRamseyRooted
