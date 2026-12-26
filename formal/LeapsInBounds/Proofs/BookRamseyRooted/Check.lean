module

public import LeapsInBounds.Proofs.BookRamseyRooted.Fast
public import LeapsInBounds.Proofs.BookRamseyRooted.Cover

@[expose] public section

/-! What a certificate for one case has to satisfy, and what follows from it. -/

open Finset LeapsInBounds.BookRamsey

namespace LeapsInBounds.Proofs.BookRamseyRooted

def redsL (H : ℕ) : ℕ := ([0, 1, 2, 3, 4].filter fun i => !bitL H (pos i i)).length

theorem redsH_eq (H : ℕ) : redsH H = redsL H := by
  have base : ([0, 1, 2, 3, 4] : List ℕ) = (List.finRange 5).map Fin.val := by decide
  unfold redsH redsL bitL
  rw [base, List.filter_map, List.length_map, ← List.toFinset_card_of_nodup
    ((List.nodup_finRange 5).filter _)]
  congr 1
  ext i
  simp

def validB (items : Items) : Bool :=
  (List.range 5).all fun t => (List.range (2 ^ tri t)).all fun s => blockOk t s (items t s)

def repsOk (p : Params) (items : Items) (bnd : List ℤ) (reps : List ℕ) : Bool :=
  reps.all fun H => decide (valueL p items H ≤ bnd.getD (redsL H) 0)

theorem repsOk_append (p : Params) (items : Items) (bnd : List ℤ) (a b : List ℕ)
    (ha : repsOk p items bnd a = true) (hb : repsOk p items bnd b = true) :
    repsOk p items bnd (a ++ b) = true := by
  unfold repsOk at *
  rw [List.all_append, ha, hb]
  rfl

theorem repsOk_chunks (p : Params) (items : Items) (bnd : List ℤ) (k n : ℕ)
    (h : ∀ j < n, repsOk p items bnd ((reps5.drop (k * j)).take k) = true)
    (big : reps5.length ≤ k * n) : repsOk p items bnd reps5 = true := by
  unfold repsOk at *
  rw [List.all_eq_true]
  intro H hH
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hH
  have kpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · omega
    · exact h
  have dm := Nat.div_add_mod i k
  have md := Nat.mod_lt i kpos
  have jlt : i / k < n := by
    rw [Nat.div_lt_iff_lt_mul kpos, Nat.mul_comm]
    omega
  refine List.all_eq_true.mp (h (i / k) jlt) _ ?_
  rw [List.mem_iff_getElem]
  have len : i % k < ((reps5.drop (k * (i / k))).take k).length := by
    rw [List.length_take, List.length_drop]
    omega
  refine ⟨i % k, len, ?_⟩
  rw [List.getElem_take, List.getElem_drop]
  congr 1

/-- The red neighbourhood of the root has `p.d` vertices and every other degree
is in `[p.lo, p.hi]`: no colouring without the two books looks like this. -/
def Excluded (m n N d lo hi : ℕ) : Prop :=
  ∀ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj], ¬ HasBook G m → ¬ HasBook Gᶜ n →
    ∀ v, G.degree v = d → (∀ x, x ≠ v → lo ≤ G.degree x) → (∀ x, x ≠ v → G.degree x ≤ hi) → False

theorem excluded (p : Params) (items : Items) (bnd : List ℤ) (valid : validB items = true)
    (reps : repsOk p items bnd reps5 = true)
    (neg : cb p.d ((p.N - 1 : ℕ) : ℤ) 5 (fun i => bnd.getD i 0) < 0) :
    Excluded p.m p.n p.N p.d p.lo p.hi := by
  intro G _ hr hb v hd hlo hhi
  refine case_excluded p rfl rfl rfl items (fun i => bnd.getD i 0) ?_ ?_ neg G hr hb v hd hlo hhi
  · intro t ht s hs
    unfold validB at valid
    rw [List.all_eq_true] at valid
    have h := valid t (List.mem_range.mpr ht)
    rw [List.all_eq_true] at h
    exact h s (List.mem_range.mpr hs)
  · intro V _ _ c adj hsym g _
    obtain ⟨σ, hσ, mem⟩ := cover c adj hsym g
    have bij := Finite.injective_iff_bijective.mp hσ
    have same := value_perm c adj hsym (p.N - 1) (blocks p items) g (Equiv.ofBijective σ bij)
    have cnt : redsH (code c adj 5 (g ∘ σ)) = redsH (code c adj 5 g) := by
      rw [redsH_code c adj hsym, redsH_code c adj hsym]
      unfold reds
      refine card_bij (fun i _ => σ i) ?_ ?_ ?_
      · intro i hi
        rw [mem_filter] at hi ⊢
        exact ⟨mem_univ _, hi.2⟩
      · intro a _ b _ h
        exact hσ h
      · intro b hb
        obtain ⟨a, rfl⟩ := bij.2 b
        rw [mem_filter] at hb
        exact ⟨a, mem_filter.mpr ⟨mem_univ _, hb.2⟩, rfl⟩
    have e : ⇑(Equiv.ofBijective σ bij) = σ := rfl
    rw [e] at same
    rw [← same, ← cnt, redsH_eq, value_eq]
    unfold repsOk at reps
    exact of_decide_eq_true (List.all_eq_true.mp reps _ mem)

end LeapsInBounds.Proofs.BookRamseyRooted
