module

public import LeapsInBounds.Proofs.RegularWindowThreeGirth
import Mathlib.Tactic

/-!
# Regular graphs of defect at most `d²`: the girth

`Reg.longPairs_sq`: in a connected `d`-regular graph (`d ≥ 2`) of diameter at most `k ≥ 4` with
`M(d, k) - e` vertices, `e ≤ d²` and `e (M(d, 2) + 1) < M(d, k)`, `LongPairs G (2k - 3)` holds (girth
at least `2k - 3`). The second condition on `e` holds for `e ≤ d²` if `k ≥ 6`, or `k = 5` and `d ≥ 4`.

* `mult_le_walk`: a vertex joined to `c` by a walk of length `r` is reached at least as often as `c`,
  with `r` more steps (`mult_le_nbr` along the walk).
* `Reg.card_le_ball`: `n ≤ #(ball c r) * M(d, s)` if `k ≤ r + s` (every vertex is within `s` of the
  ball of radius `r`).
* `Reg.mult_le_one`: so two walks of length at most `m` from `x` to `c` cost the whole ball of
  radius `k - m` around `c`, which has at least `n / M(d, m)` vertices: impossible if
  `e (M(d, m) + 1) < M(d, k)`. With `m = 2` this excludes triangles and `4`-cycles.
* Then the ball of radius `2` has `d² + 1` vertices (`ball_two`), and two walks of length at most
  `k - 2` cost all of it: impossible if `e ≤ d²`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace LeapsInBounds.Proofs.RegularWindow

open SimpleGraph Finset LeapsInBounds.Proofs.CubicWalks LeapsInBounds.Proofs.RegularWalks
  LeapsInBounds.Proofs.RegularDefectTwo LeapsInBounds.Proofs.RegularDefectOne

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {d k e : ℕ}

/-- A vertex joined to `c` by a walk `p` is reached at least as often as `c`, with `p.length` more
steps. -/
lemma mult_le_walk (x : V) (m : ℕ) {v c : V} (p : G.Walk v c) :
    mult (G := G) x m c ≤ mult (G := G) x (m + p.length) v := by
  induction p with
  | nil => simp
  | cons hadj p ih =>
    have := mult_le_nbr x (m + p.length) hadj.symm
    rw [Walk.length_cons, ← add_assoc]
    exact ih.trans this

/-- A walk of length at most `r + s` has a vertex at most `s` steps after its start and at most `r`
steps before its end. -/
lemma split_walk (r : ℕ) {v c : V} (p : G.Walk v c) : ∀ s : ℕ, p.length ≤ r + s →
    ∃ u, (∃ q : G.Walk u c, q.length ≤ r) ∧ ∃ q : G.Walk v u, q.length ≤ s := by
  induction p with
  | nil => exact fun s _ => ⟨_, ⟨Walk.nil, Nat.zero_le _⟩, ⟨Walk.nil, Nat.zero_le _⟩⟩
  | cons hadj p ih =>
    intro s hs
    by_cases hl : (Walk.cons hadj p).length ≤ r
    · exact ⟨_, ⟨Walk.cons hadj p, hl⟩, ⟨Walk.nil, Nat.zero_le _⟩⟩
    · rw [Walk.length_cons] at hs hl
      obtain ⟨u, hq, q', hq'⟩ := ih (s - 1) (by omega)
      exact ⟨u, hq, Walk.cons hadj q', by rw [Walk.length_cons]; omega⟩

namespace Reg

/-- Every vertex is within `s` of the ball of radius `r` around `c`, if `k ≤ r + s`. -/
lemma card_le_ball (h : Reg G d k e) (c : V) {r s : ℕ} (hrs : k ≤ r + s) :
    Fintype.card V ≤ #(DegreeDiameterMoore.ball G c r) * moore d s := by
  have sub : (univ : Finset V) ⊆
      (DegreeDiameterMoore.ball G c r).biUnion fun u => DegreeDiameterMoore.ball G u s := by
    intro v _
    obtain ⟨p, hp⟩ := h.conn.exists_walk_length_eq_dist v c
    obtain ⟨u, hq, hq'⟩ := split_walk r p s (by have := h.diam v c; omega)
    exact mem_biUnion.mpr
      ⟨u, DegreeDiameterMoore.mem_ball.mpr hq, DegreeDiameterMoore.mem_ball.mpr hq'⟩
  calc Fintype.card V = #(univ : Finset V) := card_univ.symm
    _ ≤ #((DegreeDiameterMoore.ball G c r).biUnion fun u => DegreeDiameterMoore.ball G u s) :=
        card_le_card sub
    _ ≤ ∑ u ∈ DegreeDiameterMoore.ball G c r, #(DegreeDiameterMoore.ball G u s) :=
        card_biUnion_le
    _ ≤ ∑ _u ∈ DegreeDiameterMoore.ball G c r, moore d s := sum_le_sum fun u _ =>
        DegreeDiameterMoore.card_ball_le (fun w => (h.regular.degree_eq w).le) u s
    _ = #(DegreeDiameterMoore.ball G c r) * moore d s := by rw [sum_const, smul_eq_mul]

/-- **No two walks of length at most `m` with the same ends**, if `e (M(d, m) + 1) < M(d, k)`. -/
lemma mult_le_one (h : Reg G d k e) {m : ℕ} (hm : m ≤ k) (hnum : e * (moore d m + 1) < moore d k)
    (x c : V) : mult (G := G) x m c ≤ 1 := by
  by_contra hc
  have hb := h.card_le x (DegreeDiameterMoore.ball G c (k - m)) fun v hv => by
    obtain ⟨p, hp⟩ := DegreeDiameterMoore.mem_ball.mp hv
    have h1 := mult_le_walk x m p
    have h2 := mult_mono (G := G) x (show m + p.length ≤ k by omega) v
    unfold defect; omega
  have hn := h.card_le_ball c (r := k - m) (s := m) (by omega)
  have hcard := h.card
  have h3 : #(DegreeDiameterMoore.ball G c (k - m)) * moore d m ≤ e * moore d m :=
    Nat.mul_le_mul_right _ hb
  have e1 : e * (moore d m + 1) = e * moore d m + e := by ring
  omega

end Reg

section girth

variable (h : Reg G d k e) (hd : 2 ≤ d) (hk : 4 ≤ k) (he : e ≤ d ^ 2)
  (hnum : e * (moore d 2 + 1) < moore d k)
include h hd hk he hnum

lemma no_triangle_sq {x a b : V} (hxa : G.Adj x a) (hab : G.Adj a b) (hbx : G.Adj b x) : False := by
  have one : [a, x] ∈ nbw G x 1 :=
    mem_nbw_succ.mpr ⟨a, [x], rfl, mem_nbw_zero.mpr rfl, by simpa using hxa, by simp⟩
  have two : [a, b, x] ∈ nbw G x 2 := mem_two hbx.symm hab.symm hxa.ne
  have h2 : 2 ≤ mult (G := G) x 2 a :=
    two_le_mult (mem_nbwLE one (by omega)) (mem_nbwLE two le_rfl) (by simp) rfl rfl
  have := h.mult_le_one (by omega) hnum x a
  omega

/-- No `4`-cycles. -/
lemma common_le_one_sq {c v : V} (hv : v ≠ c) :
    #(G.neighborFinset c ∩ G.neighborFinset v) ≤ 1 := by
  refine card_le_one.mpr fun a ha b hb => ?_
  by_contra hab
  rw [mem_inter, mem_neighborFinset, mem_neighborFinset] at ha hb
  have h2 : 2 ≤ mult (G := G) v 2 c :=
    two_le_mult (mem_nbwLE (mem_two ha.2 ha.1.symm hv) le_rfl)
      (mem_nbwLE (mem_two hb.2 hb.1.symm hv) le_rfl) (by simp [hab]) rfl rfl
  have := h.mult_le_one (by omega) hnum v c
  omega

/-- **Girth.** If `d ≥ 2`, `k ≥ 4`, `e ≤ d²` and `e (M(d, 2) + 1) < M(d, k)`, two different walks
with the same two ends have total length at least `2k - 3`. -/
theorem Reg.longPairs_sq : LongPairs G (2 * k - 3) := by
  refine longPairs_of_balanced fun x L₁ L₂ W₁ W₂ h₁ h₂ hend hp hle hle' hg => ?_
  have hc : 2 ≤ mult (G := G) x (k - 2) (W₁.headD x) :=
    two_le_mult (mem_nbwLE h₁ (by omega)) (mem_nbwLE h₂ (by omega))
      (fun c => hp (by rw [c])) rfl hend.symm
  obtain ⟨W, hW, -, card⟩ := ball_two h.regular (no_triangle_sq h hd hk he hnum) (W₁.headD x) 1
    fun u hu => common_le_one_sq h hd hk he hnum hu
  have := h.card_le x W fun w hw => by
    have := two_le_ball hk hc (hW w hw)
    unfold defect; omega
  have sq : d * (d - 1) + d = d ^ 2 := by
    obtain ⟨t, rfl⟩ : ∃ t, d = t + 1 := ⟨d - 1, by omega⟩
    rw [Nat.add_sub_cancel]; ring
  omega

end girth

end LeapsInBounds.Proofs.RegularWindow
