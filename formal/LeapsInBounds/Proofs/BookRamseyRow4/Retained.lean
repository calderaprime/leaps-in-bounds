module

public import LeapsInBounds.Proofs.BookRamseyRow4.Screen

@[expose] public section

/-!
# The row `m = 4`: the degrees the screen leaves

In a colouring of `K_N` with no red `B_4` and no blue `B_n` (`Avoiding 3 (n - 1) A`), let `u` have maximum red
degree `k`. The Goodman budget (`global_deficit_sum`) gives `k ≥ kmin` when the budget `beta` of every degree
`d < kmin` is negative. The maximum-degree screen `screenOK n N k t` with `t = tOf kf ts k` (the listed values `ts`
for `k = kf, kf + 1, …`, then `t = k - 6`) excludes every `k` from `kf` to `N - 1`. Both facts are one kernel
evaluation, `rowTable n N kmin kf ts`. Then `kmin ≤ k < kf` (`retained`); for `kmin = kf` there is no colouring
(`no_avoiding`).
-/

namespace LeapsInBounds.Proofs.BookRamseyRow4

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

/-- The cut parameter for the maximum degree `k`: the listed values from `kf` on, then `k - 6`. -/
def tOf (kf : ℤ) (ts : List ℤ) (k : ℤ) : ℤ := ts.getD (k - kf).toNat (k - 6)

/-- The budget is negative below `kmin`, and the screen excludes every degree from `kf` to `N - 1`. -/
def rowTable (n : ℤ) (N : ℕ) (kmin kf : ℕ) (ts : List ℤ) : Bool :=
  (List.range kmin).all (fun d => decide (beta N 3 (n - 1) d < 0)) &&
    (List.range (N - kf)).all (fun i => screenOK n N (kf + i : ℕ) (tOf kf ts (kf + i : ℕ)))

variable {N : ℕ} {A : Fin N → Fin N → ℤ}

theorem deg_le (h : Avoiding 3 (n - 1) A) (u : Fin N) : deg A u ≤ N - 1 := by
  have : deg A u ≤ ∑ j : Fin N, (if j = u then 0 else 1 : ℤ) := by
    unfold deg
    apply sum_le_sum
    intro j _
    split_ifs with hj
    · subst hj; rw [h.loopless]
    · rcases h.binary u j with e | e <;> rw [e]; norm_num
  have e : ∀ j : Fin N, (if j = u then (0 : ℤ) else 1) = 1 - (if u = j then 1 else 0) := by
    intro j; by_cases hj : j = u
    · simp [hj]
    · have hj' : u ≠ j := fun e => hj e.symm
      simp [hj, hj']
  rw [sum_congr rfl (fun j _ => e j), sum_sub_distrib, sum_ite_eq] at this
  simpa using this

/-- The maximum degree lies in `[kmin, kf)`. -/
theorem retained {n : ℤ} {kmin kf : ℕ} {ts : List ℤ} (hT : rowTable n N kmin kf ts = true) (hN : 0 < N)
    (h : Avoiding 3 (n - 1) A) : ∃ u, (∀ v, deg A v ≤ deg A u) ∧ (kmin : ℤ) ≤ deg A u ∧ deg A u < kf := by
  unfold rowTable at hT
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hT
  obtain ⟨hb, hs⟩ := hT
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨u, -, hu⟩ := exists_max_image univ (deg A) univ_nonempty
  have hmax : ∀ v, deg A v ≤ deg A u := fun v => hu v (mem_univ v)
  refine ⟨u, hmax, ?_, ?_⟩
  · by_contra hlt
    have hneg : ∀ i, beta N 3 (n - 1) (deg A i) < 0 := by
      intro i
      have h0 := deg_nonneg h i
      have h1 := hmax i
      obtain ⟨d, hd⟩ : ∃ d : ℕ, deg A i = d := ⟨(deg A i).toNat, by omega⟩
      rw [hd]
      exact hb d (by omega)
    have hsum := global_deficit_sum (A := A) 3 (n - 1) h.symm
    have hpos : 0 ≤ ∑ i, rowDeficit 3 (n - 1) A i :=
      sum_nonneg (fun i _ => row_deficit_nonnegative h i)
    have : ∑ i, beta N 3 (n - 1) (deg A i) < 0 := sum_neg (fun i _ => hneg i) univ_nonempty
    linarith
  · by_contra hge
    have hle := deg_le h u
    obtain ⟨i, hi⟩ : ∃ i : ℕ, deg A u = (kf + i : ℕ) := ⟨(deg A u - kf).toNat, by omega⟩
    have := hs i (by omega)
    rw [← hi] at this
    exact screen_false n h u hmax _ this

/-- With `kmin = kf` no colouring avoids both books. -/
theorem no_avoiding {n : ℤ} {k : ℕ} {ts : List ℤ} (hT : rowTable n N k k ts = true) (hN : 0 < N) :
    ¬ Avoiding 3 (n - 1) A := fun h => by
  obtain ⟨u, -, h1, h2⟩ := retained hT hN h
  omega

end LeapsInBounds.Proofs.BookRamseyRow4
