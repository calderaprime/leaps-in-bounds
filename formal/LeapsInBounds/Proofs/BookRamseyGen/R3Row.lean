module

public import LeapsInBounds.Proofs.BookRamseyGen.HistL
public import LeapsInBounds.Proofs.BookRamseyWeighted

/-!
# Book Ramsey cells: the weighted triangle row at a real cut parameter

Matrix side: every red triangle has degree sum at most `max (N + 2r + 1) ⌊3 (b + 5r) / 2⌋` (`tri_deg_le_gen`). This is
`tri_deg_le` without its cell condition: if no edge of the triangle is heavy, the three pair bounds `d + d' ≤ b + 5r`
add up to the second term.

Graph side: for every integer `t` (three times the real cut parameter) put `W_u = max 0 (t - 3 d_u)` and
`w0 = 3 max 0 (t - σ)`, with `σ` the bound above at the cell. On a red triangle `w0 ≤ W_i + W_j + W_l`, so the weighted
triangle count and the budget bound on the ordered red triangles give
`∑_u (3 λ d_u max 0 (t - 3 d_u) - 3 max 0 (t - σ) (λ d_u - f(d_u))) ≥ 0` (`r3_row`), and the same sum over a degree
histogram (`r3_hist`). With `t = 3 t₀` this is three times the row `R3_{t₀}` with the global weight `C = σ / 3`.

The file imports the light histogram chain (`HistL`, used by `HistAcc` and `HistCov`) and not `TriA`/`TriB` (which
import `Hist`, a file with the same declarations). So the five short matrix and graph lemmas it needs are restated
here with an `r3_` prefix: `r3_wsum` is `TriA.weighted_sum_gen`, and `r3_deg_gm`, `r3_beta_eq`, `r3_avoiding`,
`r3_tri_lower` are `TriB.deg_gm`, `beta_eq`, `avoiding_cell`, `tri_lower`, with the same proofs.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyGen
open Finset
open LeapsInBounds.Proofs.BookRamseyWeighted

/-! ## Matrix side -/

section Matrix
variable {N : ℕ} {r b : ℤ} {A : Fin N → Fin N → ℤ}

/-- Every red triangle has degree sum at most `max (N + 2r + 1) ((3 (b + 5r)) / 2)`, in every cell. -/
theorem tri_deg_le_gen (h : Avoiding r b A) {i j l : Fin N} (hij : A i j = 1) (hjl : A j l = 1)
    (hli : A l i = 1) :
    deg A i + deg A j + deg A l ≤ max ((N : ℤ) + 2 * r + 1) ((3 * (b + 5 * r)) / 2) := by
  have hji : A j i = 1 := (h.symm j i).trans hij
  have hlj : A l j = 1 := (h.symm l j).trans hjl
  have hil : A i l = 1 := (h.symm i l).trans hli
  by_cases h1 : b + 5 * r < deg A i + deg A j
  · have := (common_red_clique h hij h1).2 l hil hjl
    exact le_max_of_le_left (by omega)
  by_cases h2 : b + 5 * r < deg A j + deg A l
  · have := (common_red_clique h hjl h2).2 i hji hli
    exact le_max_of_le_left (by omega)
  by_cases h3 : b + 5 * r < deg A l + deg A i
  · have := (common_red_clique h hli h3).2 j hlj hij
    exact le_max_of_le_left (by omega)
  exact le_max_of_le_right (by omega)

/-- The weighted count of ordered red triangles, for arbitrary non-negative vertex weights. -/
theorem r3_wsum (h : Avoiding r b A) (W : Fin N → ℤ) (hW : ∀ i, 0 ≤ W i) (w0 : ℤ)
    (hw : ∀ i j l, A i j = 1 → A j l = 1 → A l i = 1 → w0 ≤ W i + W j + W l) :
    w0 * tripleSum (tri A) ≤ 3 * (∑ i, W i * (r * deg A i)) := by
  let f : Fin N → Fin N → Fin N → ℤ := fun i j l => W i * tri A i j l
  let g : Fin N → Fin N → Fin N → ℤ := fun i j l => W j * tri A i j l
  let t : Fin N → Fin N → Fin N → ℤ := fun i j l => W l * tri A i j l
  have eqg : tripleSum g = tripleSum f := by
    refine (congrArg tripleSum (show g = (fun i j l => f j i l) from ?_)).trans
      (triple_first_second f)
    funext i j l
    dsimp [g, f]
    rw [tri_swap h i j l]
  have eqt : tripleSum t = tripleSum g := by
    refine (congrArg tripleSum (show t = (fun i j l => g i l j) from ?_)).trans
      (triple_second_third g)
    funext i j l
    dsimp [g, t]
    rw [tri_last h i j l]
  have point (i j l : Fin N) : w0 * tri A i j l ≤ f i j l + g i j l + t i j l := by
    dsimp [f, g, t, tri]
    rcases h.binary i j with ha | ha <;> rcases h.binary j l with hb | hb <;>
      rcases h.binary l i with hc | hc <;> simp [ha, hb, hc]
    exact hw i j l ha hb hc
  have combined : w0 * tripleSum (tri A) ≤ tripleSum f + tripleSum g + tripleSum t := by
    simp only [tripleSum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
      Finset.sum_le_sum (fun l _ => point i j l)))
  have wu (i : Fin N) : W i * (∑ j, ∑ l, tri A i j l) ≤ W i * (r * deg A i) := by
    have d : (∑ j, ∑ l, tri A i j l) ≤ r * deg A i := by
      unfold deg
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      rw [tri_row h]
      rcases h.binary i j with he | he
      · simp [he]
      · simpa [he] using h.red_cap i j he
    exact mul_le_mul_of_nonneg_left d (hW i)
  have upper : tripleSum f ≤ ∑ i, W i * (r * deg A i) := by
    unfold tripleSum
    dsimp [f]
    simp only [← Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => wu i)
  rw [eqt, eqg] at combined
  linarith

end Matrix

/-! ## Graph side -/

variable [Cell]
set_option linter.concreteInstances false

variable (G : SimpleGraph (Fin Cell.N)) [DecidableRel G.Adj]

theorem r3_deg_gm (u : Fin Cell.N) : deg (graphMatrix G) u = (G.degree u : ℤ) := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  simp only [deg, graphMatrix, card_filter, Nat.cast_sum]
  apply sum_congr rfl
  intro w _
  split_ifs <;> simp

theorem r3_beta_eq (d : ℤ) : beta Cell.N (CR : ℤ) (CB : ℤ) d = fZ d := by
  simp only [beta, fZ, NV]
  ring

omit [DecidableRel G.Adj] in
theorem r3_avoiding (red : ¬ LeapsInBounds.BookRamsey.HasBook G Cell.m)
    (blue : ¬ LeapsInBounds.BookRamsey.HasBook Gᶜ Cell.n) :
    Avoiding (CR : ℤ) (CB : ℤ) (graphMatrix G) := by
  have hm := Cell.m_pos
  have hn := Cell.n_pos
  refine avoiding_graphMatrix ?_ ?_ G red blue
  · simp only [CR]; omega
  · simp only [CB]; omega

/-- The budget bounds the ordered red triangles from below. -/
theorem r3_tri_lower (red : ¬ LeapsInBounds.BookRamsey.HasBook G Cell.m)
    (blue : ¬ LeapsInBounds.BookRamsey.HasBook Gᶜ Cell.n) :
    (CR : ℤ) * (∑ u, (G.degree u : ℤ)) - ∑ u, fZ (G.degree u) ≤ tripleSum (tri (graphMatrix G)) := by
  have h := r3_avoiding G red blue
  have := triangle_lower h
  rw [global_deficit_sum (CR : ℤ) (CB : ℤ) h.symm] at this
  simpa only [r3_deg_gm, r3_beta_eq] using this

/-- The triangle degree-sum bound of the cell, `σ = max (N + 2λ + 1) ⌊3 (n - 1 + 5λ) / 2⌋`. -/
def sigR : ℤ := max ((Cell.N : ℤ) + 2 * (CR : ℤ) + 1) ((3 * ((CB : ℤ) + 5 * (CR : ℤ))) / 2)

/-- Three times the weighted triangle row at the cut parameter `t / 3`, at one vertex of degree `d`. -/
def r3G (t d : ℤ) : ℤ := 3 * (CR : ℤ) * d * max 0 (t - 3 * d) - 3 * max 0 (t - sigR) * ((CR : ℤ) * d - fZ d)

/-- The weighted triangle row holds in every graph of the cell, for every integer `t`. -/
theorem r3_row (red : ¬ LeapsInBounds.BookRamsey.HasBook G Cell.m)
    (blue : ¬ LeapsInBounds.BookRamsey.HasBook Gᶜ Cell.n) (t : ℤ) :
    0 ≤ ∑ u, r3G t (G.degree u) := by
  classical
  have h := r3_avoiding G red blue
  have lower := r3_tri_lower G red blue
  have hw0 : 0 ≤ 3 * max 0 (t - sigR) := by have := le_max_left (0 : ℤ) (t - sigR); linarith
  have up := r3_wsum h (fun i => max 0 (t - 3 * (G.degree i : ℤ))) (fun i => le_max_left _ _)
    (3 * max 0 (t - sigR)) (by
      intro i j l hij hjl hli
      have hs := tri_deg_le_gen h hij hjl hli
      rw [r3_deg_gm, r3_deg_gm, r3_deg_gm] at hs
      have hsig : max ((Cell.N : ℤ) + 2 * (CR : ℤ) + 1) ((3 * ((CB : ℤ) + 5 * (CR : ℤ))) / 2) = sigR := rfl
      rw [hsig] at hs
      have a1 := le_max_right 0 (t - 3 * (G.degree i : ℤ))
      have a2 := le_max_right 0 (t - 3 * (G.degree j : ℤ))
      have a3 := le_max_right 0 (t - 3 * (G.degree l : ℤ))
      have b1 := le_max_left 0 (t - 3 * (G.degree i : ℤ))
      have b2 := le_max_left 0 (t - 3 * (G.degree j : ℤ))
      have b3 := le_max_left 0 (t - 3 * (G.degree l : ℤ))
      rcases le_total (t - sigR) 0 with h0 | h0
      · rw [max_eq_left h0]; linarith
      · rw [max_eq_right h0]; linarith)
  have l2 := mul_le_mul_of_nonneg_left lower hw0
  have hsum : ∑ u, r3G t (G.degree u) =
      3 * (∑ i, max 0 (t - 3 * (G.degree i : ℤ)) * ((CR : ℤ) * deg (graphMatrix G) i)) -
        3 * max 0 (t - sigR) * ((CR : ℤ) * (∑ u, (G.degree u : ℤ)) - ∑ u, fZ (G.degree u)) := by
    simp only [r3G, r3_deg_gm, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    ring
  rw [hsum]
  linarith

/-- The weighted triangle row on the degree histogram: for degrees in the window `vals`,
`∑_{d ∈ vals} n_d r3G t d ≥ 0`, where `n_d = nDeg G d`. -/
theorem r3_hist (vals : List ℕ) (hnd : vals.Nodup) (hdeg : ∀ u, G.degree u ∈ vals)
    (red : ¬ LeapsInBounds.BookRamsey.HasBook G Cell.m) (blue : ¬ LeapsInBounds.BookRamsey.HasBook Gᶜ Cell.n)
    (t : ℤ) : 0 ≤ (vals.map (fun d => (nDeg G d : ℤ) * r3G t (d : ℤ))).sum := by
  classical
  have h := r3_row G red blue t
  rw [sum_fiber (fun u => G.degree u) vals hnd hdeg (fun d => r3G t (d : ℤ))] at h
  refine h.trans_eq ?_
  congr 1
  apply List.map_congr_left
  intro d _
  simp only [nDeg]
  ring

end LeapsInBounds.Proofs.BookRamseyGen
