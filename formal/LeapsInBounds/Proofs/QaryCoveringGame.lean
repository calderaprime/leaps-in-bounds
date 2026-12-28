module

public import LeapsInBounds.Statements.CoveringCode
public import LeapsInBounds.Proofs.QaryCoveringGreedy
import Mathlib.Tactic

/-!
# The partition-matrix game for `K_q(n, n - 4)`

W. Haas, I. Halupczok and J.-C. Schlage-Puchta (*Lower bounds for q-ary codes with
large covering radius*, Electron. J. Combin. 16 (2009) #R133) lower-bound
`K_q(n, n - k)` with a game: the codewords' columns are partitions of the `M`
codewords into `q` symbol classes; choosing one class per column (a symbol of a
word `x`), every codeword must end up in fewer than `k` chosen classes, i.e. agree
with `x` in fewer than `k` coordinates, so `x` is farther than `n - k` from the
code (their Theorem 2). Only the numbers of codewords with `0, …, k - 1`
agreements so far matter (the *state*).

This module treats `k = 4`. A table `G` (a bitmask over `(d, state)`, computed
outside Lean) lists states declared winning after `d` columns. `verify` checks,
for every declared state, that no column can split it into `q` *bad* parts --
a part is bad if it contains a codeword with three agreements or leads to an
undeclared state. It suffices to rule out sums of `q` *minimal* bad parts
bounded by the state (`mins`, `canFit`), since every bad part dominates a minimal
one (`exists_min`). `game_sound` follows a real code column by column, and
`lowerBound_game` concludes `K_q(n, n - 4) > M` when the starting state
`(M, 0, 0, 0)` is declared. The kernel evaluates `verify` once per instance
(`decide +kernel`; no `native_decide`).

Agreement counting (`agr`, `agr_succ`) is reused from `QaryCoveringGreedy`.
Written by AI agents (Claude) for the covering-code run of 2026-12-27.
-/

namespace LeapsInBounds.Proofs.QaryCoveringGame

open LeapsInBounds.CoveringCode Finset QaryCoveringGreedy

/-! ## The finite check -/

/-- Counts of codewords with `0, 1, 2, 3` agreements (a state, or a part of it). -/
public abbrev V := ℕ × ℕ × ℕ × ℕ

@[expose] public def vle (v w : V) : Bool :=
  decide (v.1 ≤ w.1) && decide (v.2.1 ≤ w.2.1) && decide (v.2.2.1 ≤ w.2.2.1) &&
    decide (v.2.2.2 ≤ w.2.2.2)

@[expose] public def vsub (w v : V) : V :=
  (w.1 - v.1, w.2.1 - v.2.1, w.2.2.1 - v.2.2.1, w.2.2.2 - v.2.2.2)

/-- The state after the codewords counted by `v` gain one agreement. -/
@[expose] public def next (L v : V) : V :=
  (L.1 - v.1, L.2.1 - v.2.1 + v.1, L.2.2.1 - v.2.2.1 + v.2.1, L.2.2.2 - v.2.2.2 + v.2.2.1)

/-- Bit position of state `L` after `d` columns (`L.1` is determined by the rest). -/
@[expose] public def idx (M d : ℕ) (L : V) : ℕ :=
  d * (M + 1) ^ 3 + (L.2.1 + (M + 1) * (L.2.2.1 + (M + 1) * L.2.2.2))

@[expose] public def inG (G M d : ℕ) (L : V) : Bool := G.testBit (idx M d L)

/-- All parts `v ≤ L`. -/
@[expose] public def box (L : V) : List V :=
  (List.range (L.1 + 1)).flatMap fun a => (List.range (L.2.1 + 1)).flatMap fun b =>
    (List.range (L.2.2.1 + 1)).flatMap fun c => (List.range (L.2.2.2 + 1)).map fun e => (a, b, c, e)

@[expose] public def bad (G M d : ℕ) (L v : V) : Bool :=
  v.2.2.2 != 0 || !inG G M (d + 1) (next L v)

/-- A bad part that player P may use when every class has at least `mm` codewords. -/
@[expose] public def badm (G M d mm : ℕ) (L v : V) : Bool :=
  bad G M d L v && decide (mm ≤ v.1 + v.2.1 + v.2.2.1 + v.2.2.2)

/-- The parts one below `v` in a single component. -/
@[expose] public def preds (v : V) : List V :=
  (if v.1 = 0 then [] else [(v.1 - 1, v.2.1, v.2.2.1, v.2.2.2)]) ++
  (if v.2.1 = 0 then [] else [(v.1, v.2.1 - 1, v.2.2.1, v.2.2.2)]) ++
  (if v.2.2.1 = 0 then [] else [(v.1, v.2.1, v.2.2.1 - 1, v.2.2.2)]) ++
  (if v.2.2.2 = 0 then [] else [(v.1, v.2.1, v.2.2.1, v.2.2.2 - 1)])

@[expose] public def isMin (G M d mm : ℕ) (L v : V) : Bool :=
  badm G M d mm L v && (preds v).all fun p => !badm G M d mm L p

@[expose] public def mins (G M d mm : ℕ) (L : V) : List V := (box L).filter (isMin G M d mm L)

/-- Some `t` parts from `ms` fit together below `rem`. -/
@[expose] public def canFit (ms : List V) : ℕ → V → Bool
  | 0, _ => true
  | t + 1, rem => ms.any fun m => vle m rem && canFit ms t (vsub rem m)

@[expose] public def stateOK (G M q d mm : ℕ) (L : V) : Bool := !canFit (mins G M d mm L) q L

@[expose] public def verify (G M q n mm : ℕ) : Bool :=
  (List.range n).all fun d => (box (0, M, M, M)).all fun L =>
    !decide (L.2.1 + L.2.2.1 + L.2.2.2 ≤ M) ||
      !inG G M d (M - L.2.1 - L.2.2.1 - L.2.2.2, L.2.1, L.2.2.1, L.2.2.2) ||
      stateOK G M q d mm (M - L.2.1 - L.2.2.1 - L.2.2.2, L.2.1, L.2.2.1, L.2.2.2)

/-- One layer `d` of `verify`. -/
@[expose] public def verifyLayer (G M q mm d : ℕ) : Bool :=
  (box (0, M, M, M)).all fun L =>
    !decide (L.2.1 + L.2.2.1 + L.2.2.2 ≤ M) ||
      !inG G M d (M - L.2.1 - L.2.2.1 - L.2.2.2, L.2.1, L.2.2.1, L.2.2.2) ||
      stateOK G M q d mm (M - L.2.1 - L.2.2.1 - L.2.2.2, L.2.1, L.2.2.1, L.2.2.2)

public theorem verify_eq_layers (G M q n mm : ℕ) :
    verify G M q n mm = (List.range n).all fun d => verifyLayer G M q mm d := rfl

/-- The states of one layer whose second component (codewords with one agreement) is `b`. -/
@[expose] public def chunk (G M q mm d b : ℕ) : Bool :=
  ((List.range (M + 1)).flatMap fun c => (List.range (M + 1)).map fun e => ((0 : ℕ), b, c, e)).all
    fun L => !decide (L.2.1 + L.2.2.1 + L.2.2.2 ≤ M) ||
      !inG G M d (M - L.2.1 - L.2.2.1 - L.2.2.2, L.2.1, L.2.2.1, L.2.2.2) ||
      stateOK G M q d mm (M - L.2.1 - L.2.2.1 - L.2.2.2, L.2.1, L.2.2.1, L.2.2.2)

public theorem verifyLayer_eq_chunks (G M q mm d : ℕ) :
    verifyLayer G M q mm d = (List.range (M + 1)).all fun b => chunk G M q mm d b := by
  simp only [verifyLayer, chunk, box, List.all_flatMap, Nat.zero_add, List.range_one, List.all_cons, List.all_nil,
    Bool.and_true]

/-! ## Soundness of the check -/

public theorem vle_iff (v w : V) : vle v w = true ↔
    v.1 ≤ w.1 ∧ v.2.1 ≤ w.2.1 ∧ v.2.2.1 ≤ w.2.2.1 ∧ v.2.2.2 ≤ w.2.2.2 := by
  simp [vle, and_assoc]

public theorem mem_box {v L : V} (h : vle v L = true) : v ∈ box L := by
  rw [vle_iff] at h
  obtain ⟨a, b, c, e⟩ := v
  simp only at h
  simp only [box, List.mem_flatMap, List.mem_range, List.mem_map]
  exact ⟨a, by omega, b, by omega, c, by omega, e, by omega, rfl⟩

public theorem mem_preds {p v : V} (h : p ∈ preds v) :
    vle p v = true ∧ p.1 + p.2.1 + p.2.2.1 + p.2.2.2 + 1 = v.1 + v.2.1 + v.2.2.1 + v.2.2.2 := by
  obtain ⟨a, b, c, e⟩ := v
  simp only [preds, List.mem_append] at h
  rw [vle_iff]
  rcases h with ((h | h) | h) | h <;> split_ifs at h with h0 <;> simp only [List.not_mem_nil,
    List.mem_singleton] at h <;> subst h <;> simp only <;> omega

/-- Every bad part below `L` dominates a minimal bad part. -/
public theorem exists_min (G M d mm : ℕ) (L : V) : ∀ (s : ℕ) (v : V),
    v.1 + v.2.1 + v.2.2.1 + v.2.2.2 = s → vle v L = true → badm G M d mm L v = true →
    ∃ m ∈ mins G M d mm L, vle m v = true := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro v hs hvL hb
    by_cases hm : isMin G M d mm L v = true
    · exact ⟨v, List.mem_filter.mpr ⟨mem_box hvL, hm⟩, by rw [vle_iff]; omega⟩
    · have hp : ∃ p ∈ preds v, badm G M d mm L p = true := by
        by_contra hno
        push Not at hno
        apply hm
        simp only [isMin, hb, Bool.true_and, List.all_eq_true, Bool.not_eq_true']
        intro p hp
        simpa using hno p hp
      obtain ⟨p, hpv, hpb⟩ := hp
      obtain ⟨hle, hsum⟩ := mem_preds hpv
      have hpL : vle p L = true := by
        rw [vle_iff] at hle hvL ⊢
        omega
      obtain ⟨m, hm', hmp⟩ := ih _ (by omega) p rfl hpL hpb
      refine ⟨m, hm', ?_⟩
      rw [vle_iff] at hmp hle ⊢
      omega

/-- If `t` parts from `ms` sum to at most `rem` componentwise, `canFit` finds them. -/
public theorem canFit_of (ms : List V) : ∀ (t : ℕ) (f : Fin t → V) (rem : V), (∀ i, f i ∈ ms) →
    ∑ i, (f i).1 ≤ rem.1 → ∑ i, (f i).2.1 ≤ rem.2.1 → ∑ i, (f i).2.2.1 ≤ rem.2.2.1 →
    ∑ i, (f i).2.2.2 ≤ rem.2.2.2 → canFit ms t rem = true
  | 0, _, _, _, _, _, _, _ => rfl
  | t + 1, f, rem, hf, h1, h2, h3, h4 => by
    simp only [Fin.sum_univ_succ] at h1 h2 h3 h4
    simp only [canFit, List.any_eq_true, Bool.and_eq_true]
    refine ⟨f 0, hf 0, by rw [vle_iff]; omega, ?_⟩
    exact canFit_of ms t (fun i => f i.succ) _ (fun i => hf _)
      (by simp only [vsub]; omega) (by simp only [vsub]; omega) (by simp only [vsub]; omega)
      (by simp only [vsub]; omega)

/-! ## Following a real code -/

section Real

variable {q n M : ℕ}

/-- Numbers of codewords (rows `j`) with `0, 1, 2, 3` agreements. -/
@[expose] public def lev (m : Fin M → ℕ) : V :=
  ((univ.filter fun j => m j = 0).card, (univ.filter fun j => m j = 1).card,
    (univ.filter fun j => m j = 2).card, (univ.filter fun j => m j = 3).card)

/-- The part of the state in symbol class `a` of a column `col`. -/
@[expose] public def part (m : Fin M → ℕ) (col : Fin M → Fin q) (a : Fin q) : V :=
  ((univ.filter fun j => m j = 0 ∧ col j = a).card, (univ.filter fun j => m j = 1 ∧ col j = a).card,
    (univ.filter fun j => m j = 2 ∧ col j = a).card, (univ.filter fun j => m j = 3 ∧ col j = a).card)

public theorem sum_part (m : Fin M → ℕ) (col : Fin M → Fin q) (l : ℕ) :
    ∑ a, (univ.filter fun j => m j = l ∧ col j = a).card = (univ.filter fun j => m j = l).card := by
  classical
  rw [card_eq_sum_card_fiberwise (f := col) (s := univ.filter fun j => m j = l) (t := univ)
    (by intro j _; simp)]
  refine sum_congr rfl fun a _ => ?_
  rw [filter_filter]

public theorem part_le (m : Fin M → ℕ) (col : Fin M → Fin q) (a : Fin q) :
    vle (part m col a) (lev m) = true := by
  rw [vle_iff]
  simp only [part, lev]
  refine ⟨card_le_card ?_, card_le_card ?_, card_le_card ?_, card_le_card ?_⟩ <;>
    exact fun j hj => by simp only [mem_filter] at hj ⊢; exact ⟨hj.1, hj.2.1⟩

public theorem size_part (m : Fin M → ℕ) (hm : ∀ j, m j < 4) (col : Fin M → Fin q) (a : Fin q) :
    (part m col a).1 + (part m col a).2.1 + (part m col a).2.2.1 + (part m col a).2.2.2 =
      (univ.filter fun j => col j = a).card := by
  classical
  have h := card_eq_sum_card_fiberwise (f := m) (s := univ.filter fun j => col j = a) (t := range 4)
    (by intro j _; simpa using hm j)
  simp only [sum_range_succ, sum_range_zero, zero_add, filter_filter] at h
  simp only [part]
  rw [h]
  simp only [and_comm]

public theorem lev_sum (m : Fin M → ℕ) (hm : ∀ j, m j < 4) :
    (lev m).1 + (lev m).2.1 + (lev m).2.2.1 + (lev m).2.2.2 = M := by
  classical
  have h := card_eq_sum_card_fiberwise (f := m) (s := (univ : Finset (Fin M))) (t := range 4)
    (by intro j _; simpa using hm j)
  simp only [card_univ, Fintype.card_fin, sum_range_succ, sum_range_zero, zero_add] at h
  simp only [lev]
  omega

/-- One column: the new state is `next`, and nobody reaches four agreements. -/
public theorem lev_step (m : Fin M → ℕ) (hm : ∀ j, m j < 4) (col : Fin M → Fin q) (a : Fin q)
    (h3 : (part m col a).2.2.2 = 0) :
    (∀ j, m j + (if a = col j then 1 else 0) < 4) ∧
      lev (fun j => m j + (if a = col j then 1 else 0)) = next (lev m) (part m col a) := by
  classical
  have hz : ∀ j, m j = 3 → col j ≠ a := by
    intro j hj hc
    have : j ∈ univ.filter fun j => m j = 3 ∧ col j = a := by simp [hj, hc]
    simp only [part] at h3
    rw [card_eq_zero] at h3
    simp [h3] at this
  refine ⟨fun j => ?_, ?_⟩
  · have := hm j
    split_ifs with hac
    · have : m j ≠ 3 := fun h => hz j h hac.symm
      omega
    · omega
  -- counting each level
  have cnt : ∀ l : ℕ, (univ.filter fun j => m j + (if a = col j then 1 else 0) = l).card =
      (univ.filter fun j => m j = l ∧ col j ≠ a).card +
        (if l = 0 then 0 else (univ.filter fun j => m j = l - 1 ∧ col j = a).card) := by
    intro l
    split_ifs with hl
    · subst hl
      rw [add_zero]
      congr 1
      ext j
      by_cases hac : a = col j <;> simp [hac, eq_comm (a := col j)]
    · rw [← card_union_of_disjoint]
      · congr 1
        ext j
        by_cases hac : a = col j
        · simp [hac]
          omega
        · simp [hac, Ne.symm hac]
      · rw [disjoint_filter]
        intro j _ h1 h2
        exact h1.2 h2.2
  have sub : ∀ l : ℕ, (univ.filter fun j => m j = l ∧ col j ≠ a).card =
      (univ.filter fun j => m j = l).card - (univ.filter fun j => m j = l ∧ col j = a).card := by
    intro l
    have h := card_filter_add_card_filter_not (s := univ.filter fun j => m j = l) (fun j => col j = a)
    simp only [filter_filter] at h
    simp only [ne_eq]
    omega
  simp only [lev, next, part]
  rw [cnt 0, cnt 1, cnt 2, cnt 3, sub 0, sub 1, sub 2, sub 3]
  simp

end Real

/-- The game, followed through the remaining columns of a real code. -/
public theorem game_sound {q n M G mm : ℕ} (hver : verify G M q n mm = true)
    (w : Fin M → Fin n → Fin q) (base : Fin M → ℕ)
    (hcls : ∀ (i : Fin n) (a : Fin q), mm ≤ (univ.filter fun j => w j i = a).card) :
    ∀ (t d : ℕ), d + t = n → ∀ x : Fin n → Fin q, (∀ j, base j + agr x (w j) d < 4) →
      inG G M d (lev fun j => base j + agr x (w j) d) = true →
      ∃ x' : Fin n → Fin q, ∀ j, base j + agr x' (w j) n < 4 := by
  intro t
  induction t with
  | zero =>
    intro d hd x hx _
    exact ⟨x, by simpa [← hd] using hx⟩
  | succ t ih =>
    intro d hd x hx hG
    have hdn : d < n := by omega
    set m : Fin M → ℕ := fun j => base j + agr x (w j) d with hmdef
    set col : Fin M → Fin q := fun j => w j ⟨d, hdn⟩ with hcol
    -- the declared state passes the check
    have hok : stateOK G M q d mm (lev m) = true := by
      have hs := lev_sum m hx
      simp only [verify, List.all_eq_true, List.mem_range] at hver
      have := hver d hdn (0, (lev m).2.1, (lev m).2.2.1, (lev m).2.2.2)
        (mem_box (by rw [vle_iff]; simp only; omega))
      have e : (M - (lev m).2.1 - (lev m).2.2.1 - (lev m).2.2.2, (lev m).2.1, (lev m).2.2.1,
          (lev m).2.2.2) = lev m := by
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp only <;> omega
      simp only [e, hG] at this
      simpa [show (lev m).2.1 + (lev m).2.2.1 + (lev m).2.2.2 ≤ M by omega] using this
    -- some class is not bad
    have hgood : ∃ a, bad G M d (lev m) (part m col a) = false := by
      by_contra hall
      push Not at hall
      have hall' : ∀ a, badm G M d mm (lev m) (part m col a) = true := fun a => by
        have h1 : bad G M d (lev m) (part m col a) = true := by simpa using hall a
        have h2 := size_part m hx col a
        have h3 : mm ≤ (univ.filter fun j => col j = a).card := hcls ⟨d, hdn⟩ a
        simp only [badm, h1, Bool.true_and, decide_eq_true_eq]
        omega
      have hmin := fun a => exists_min G M d mm (lev m) _ (part m col a) rfl (part_le m col a) (hall' a)
      choose f hf hfv using hmin
      have hfit : canFit (mins G M d mm (lev m)) q (lev m) = true := by
        have hle : ∀ a, (f a).1 ≤ (part m col a).1 ∧ (f a).2.1 ≤ (part m col a).2.1 ∧
            (f a).2.2.1 ≤ (part m col a).2.2.1 ∧ (f a).2.2.2 ≤ (part m col a).2.2.2 :=
          fun a => (vle_iff _ _).mp (hfv a)
        refine canFit_of _ q f _ hf ?_ ?_ ?_ ?_
        · calc ∑ a, (f a).1 ≤ ∑ a, (part m col a).1 := sum_le_sum fun a _ => (hle a).1
            _ = (lev m).1 := sum_part m col 0
        · calc ∑ a, (f a).2.1 ≤ ∑ a, (part m col a).2.1 := sum_le_sum fun a _ => (hle a).2.1
            _ = (lev m).2.1 := sum_part m col 1
        · calc ∑ a, (f a).2.2.1 ≤ ∑ a, (part m col a).2.2.1 := sum_le_sum fun a _ => (hle a).2.2.1
            _ = (lev m).2.2.1 := sum_part m col 2
        · calc ∑ a, (f a).2.2.2 ≤ ∑ a, (part m col a).2.2.2 := sum_le_sum fun a _ => (hle a).2.2.2
            _ = (lev m).2.2.2 := sum_part m col 3
      simp [stateOK, hfit] at hok
    obtain ⟨a, ha⟩ := hgood
    simp only [bad, Bool.or_eq_false_iff, bne_eq_false_iff_eq, Bool.not_eq_false'] at ha
    obtain ⟨h3, hnext⟩ := ha
    obtain ⟨hlt, hlev⟩ := lev_step m hx col a h3
    have hagr : ∀ j, base j + agr (Function.update x ⟨d, hdn⟩ a) (w j) (d + 1) =
        m j + (if a = col j then 1 else 0) := fun j => by
      rw [agr_succ hdn x (w j) a]
      simp only [hmdef, col]
      omega
    refine ih (d + 1) (by omega) (Function.update x ⟨d, hdn⟩ a) (fun j => by rw [hagr]; exact hlt j) ?_
    have : (lev fun j => base j + agr (Function.update x ⟨d, hdn⟩ a) (w j) (d + 1)) =
        lev fun j => m j + (if a = col j then 1 else 0) := by
      simp only [hagr]
    rw [this, hlev]
    exact hnext

/-- If the table passes `verify` and declares the start `(M, 0, 0, 0)`, then
`K_q(n, n - 4) ≥ M + 1`. -/
public theorem lowerBound_game {q n R M G : ℕ} (hR : R + 4 = n) (hq : 0 < q)
    (hver : verify G M q n 0 = true) (hstart : inG G M 0 (M, 0, 0, 0) = true) :
    LowerBound q n R (M + 1) := by
  classical
  intro C hC
  by_contra hlt
  have hle : C.card ≤ M := by omega
  let x0 : Fin n → Fin q := fun _ => ⟨0, hq⟩
  obtain ⟨c0, hc0, -⟩ := hC x0
  have hlen : C.toList.length ≤ M := by rw [Finset.length_toList]; exact hle
  let w : Fin M → Fin n → Fin q := fun r => C.toList.getD r.val c0
  have hw : ∀ c ∈ C, ∃ r : Fin M, w r = c := by
    intro c hc
    obtain ⟨i, hi, hci⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hc)
    exact ⟨⟨i, by omega⟩, by
      simp only [w, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, hci]⟩
  have h0 : (lev fun j => (fun _ => 0) j + agr x0 (w j) 0) = (M, 0, 0, 0) := by
    simp [lev, agr_zero]
  obtain ⟨x, hx⟩ := game_sound hver w (fun _ => 0) (fun _ _ => Nat.zero_le _) n 0 (by omega) x0 (fun j => by simp [agr_zero])
    (by rw [h0]; exact hstart)
  obtain ⟨c, hc, hd⟩ := hC x
  obtain ⟨r, rfl⟩ := hw c hc
  have h1 := hx r
  simp only [zero_add] at h1
  have hagr : agr x (w r) n = (univ.filter fun i : Fin n => x i = w r i).card := by
    unfold agr
    congr 1
    ext i
    simp
  have hsum := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => x i = w r i)
  rw [card_univ, Fintype.card_fin] at hsum
  have : hammingDist x (w r) = (univ.filter fun i : Fin n => ¬ x i = w r i).card := rfl
  omega

/-- Three agreements allowed less: start every codeword at one agreement. If the table
passes `verify` and declares `(0, M, 0, 0)`, then `K_q(n, n - 3) ≥ M + 1`. -/
public theorem lowerBound_game3 {q n R M G : ℕ} (hR : R + 3 = n) (hq : 0 < q)
    (hver : verify G M q n 0 = true) (hstart : inG G M 0 (0, M, 0, 0) = true) :
    LowerBound q n R (M + 1) := by
  classical
  intro C hC
  by_contra hlt
  have hle : C.card ≤ M := by omega
  let x0 : Fin n → Fin q := fun _ => ⟨0, hq⟩
  obtain ⟨c0, hc0, -⟩ := hC x0
  have hlen : C.toList.length ≤ M := by rw [Finset.length_toList]; exact hle
  let w : Fin M → Fin n → Fin q := fun r => C.toList.getD r.val c0
  have hw : ∀ c ∈ C, ∃ r : Fin M, w r = c := by
    intro c hc
    obtain ⟨i, hi, hci⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hc)
    exact ⟨⟨i, by omega⟩, by
      simp only [w, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, hci]⟩
  have h0 : (lev fun j => (fun _ => 1) j + agr x0 (w j) 0) = (0, M, 0, 0) := by
    simp [lev, agr_zero]
  obtain ⟨x, hx⟩ := game_sound hver w (fun _ => 1) (fun _ _ => Nat.zero_le _) n 0 (by omega) x0 (fun j => by simp [agr_zero])
    (by rw [h0]; exact hstart)
  obtain ⟨c, hc, hd⟩ := hC x
  obtain ⟨r, rfl⟩ := hw c hc
  have h1 := hx r
  have hagr : agr x (w r) n = (univ.filter fun i : Fin n => x i = w r i).card := by
    unfold agr
    congr 1
    ext i
    simp
  have hsum := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => x i = w r i)
  rw [card_univ, Fintype.card_fin] at hsum
  have : hammingDist x (w r) = (univ.filter fun i : Fin n => ¬ x i = w r i).card := rfl
  omega

/-- HHS Theorem 9 with the chain `0 < 2`, radius `n - 3`. If some column has a symbol class with
at most one codeword, move that column first and take the class (the table `G₀`, checked with
`mm = 0`, must declare the resulting states after one column); otherwise every class has at least
two codewords and the table `G₂`, checked with `mm = 2`, applies from the start. -/
public theorem lowerBound_game3_two {q n R M G₀ G₂ : ℕ} (hR : R + 3 = n) (hq : 0 < q)
    (hver₀ : verify G₀ M q n 0 = true) (hver₂ : verify G₂ M q n 2 = true)
    (hstart₂ : inG G₂ M 0 (0, M, 0, 0) = true)
    (h₀ : inG G₀ M 1 (0, M, 0, 0) = true) (h₁ : inG G₀ M 1 (0, M - 1, 1, 0) = true) :
    LowerBound q n R (M + 1) := by
  classical
  intro C hC
  by_contra hlt
  have hle : C.card ≤ M := by omega
  have hn : 0 < n := by omega
  let x0 : Fin n → Fin q := fun _ => ⟨0, hq⟩
  obtain ⟨c0, hc0, -⟩ := hC x0
  have hlen : C.toList.length ≤ M := by rw [Finset.length_toList]; exact hle
  let w : Fin M → Fin n → Fin q := fun r => C.toList.getD r.val c0
  have hw : ∀ c ∈ C, ∃ r : Fin M, w r = c := by
    intro c hc
    obtain ⟨i, hi, hci⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hc)
    exact ⟨⟨i, by omega⟩, by
      simp only [w, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, hci]⟩
  -- a word with at most two agreements with every row contradicts the covering
  have finish : ∀ x : Fin n → Fin q, (∀ j, 1 + agr x (w j) n < 4) → False := by
    intro x hx
    obtain ⟨c, hc, hd⟩ := hC x
    obtain ⟨r, rfl⟩ := hw c hc
    have h1 := hx r
    have hagr : agr x (w r) n = (univ.filter fun i : Fin n => x i = w r i).card := by
      unfold agr
      congr 1
      ext i
      simp
    have hsum := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => x i = w r i)
    rw [card_univ, Fintype.card_fin] at hsum
    have : hammingDist x (w r) = (univ.filter fun i : Fin n => ¬ x i = w r i).card := rfl
    omega
  by_cases hbig : ∀ (i : Fin n) (a : Fin q), 2 ≤ (univ.filter fun j => w j i = a).card
  · have h0 : (lev fun j => (fun _ => 1) j + agr x0 (w j) 0) = (0, M, 0, 0) := by
      simp [lev, agr_zero]
    obtain ⟨x, hx⟩ := game_sound hver₂ w (fun _ => 1) hbig n 0 (by omega) x0
      (fun j => by simp [agr_zero]) (by rw [h0]; exact hstart₂)
    exact finish x hx
  · push Not at hbig
    obtain ⟨i0, a0, hsmall⟩ := hbig
    let z : Fin n := ⟨0, hn⟩
    let σ : Equiv.Perm (Fin n) := Equiv.swap z i0
    let w' : Fin M → Fin n → Fin q := fun j i => w j (σ i)
    let x1 : Fin n → Fin q := fun _ => a0
    have hagr1 : ∀ j, 1 + agr x1 (w' j) 1 = 1 + (if a0 = w j i0 then 1 else 0) := by
      intro j
      have hx1 : Function.update x1 z a0 = x1 := by
        funext i
        simp [x1, Function.update_apply]
      have := agr_succ hn x1 (w' j) a0
      rw [hx1, agr_zero] at this
      have hw0 : w' j z = w j i0 := by simp [w', σ, z]
      rw [this, hw0]
      omega
    set s := (univ.filter fun j => w j i0 = a0).card with hs
    have hlev1 : (lev fun j => (fun _ => 1) j + agr x1 (w' j) 1) = (0, M - s, s, 0) := by
      have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (Fin M)))
        (fun j => w j i0 = a0)
      rw [card_univ, Fintype.card_fin] at hsplit
      simp only [lev, hagr1]
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
      · simp
      · simp only
        have : (univ.filter fun j : Fin M => 1 + (if a0 = w j i0 then 1 else 0) = 1) =
            univ.filter fun j => ¬ w j i0 = a0 := by
          ext j
          by_cases h : a0 = w j i0 <;> simp [h, eq_comm]
        rw [this]
        omega
      · simp only
        have : (univ.filter fun j : Fin M => 1 + (if a0 = w j i0 then 1 else 0) = 2) =
            univ.filter fun j => w j i0 = a0 := by
          ext j
          by_cases h : a0 = w j i0 <;> simp [h, eq_comm]
        rw [this]
      · simp only
        rw [card_eq_zero, filter_eq_empty_iff]
        intro j _
        split_ifs <;> omega
    have hstart1 : inG G₀ M 1 (lev fun j => (fun _ => 1) j + agr x1 (w' j) 1) = true := by
      rw [hlev1]
      rcases (show s = 0 ∨ s = 1 by omega) with h | h
      · rw [h, Nat.sub_zero]
        exact h₀
      · rw [h]
        exact h₁
    obtain ⟨x', hx'⟩ := game_sound hver₀ w' (fun _ => 1) (fun _ _ => Nat.zero_le _) (n - 1) 1
      (by omega) x1 (fun j => by rw [hagr1]; split_ifs <;> omega) hstart1
    apply finish fun i => x' (σ i)
    intro j
    have h := hx' j
    have heq : agr (fun i => x' (σ i)) (w j) n = agr x' (w' j) n := by
      unfold agr
      refine (Finset.card_equiv σ fun i => ?_).symm
      simp only [mem_filter, mem_univ, true_and, w', σ, Equiv.swap_apply_self, Fin.is_lt]
    rw [heq]
    exact h

/-! ## Tables and instances -/
/-- Winning states for `q = 4`, `n = 10`, `M = 7`. -/
@[expose] public def table_4_10_7 : ℕ :=
  0x100000000000001030000000000010307000000000103070f0000000103070f1f00000103070f1f3f000103070f1f3f7f0103070f1f3f7fff00000000000000000000000000000000000000000000000000000000000000000000000103070f1f00000103070f1f3f000103070f1f3f7f0103070f1f3f7fff0000000000000000000000000000000000000000000000000000000000000000000000000000001f00000000070f1f3f000103070f1f3f7f0103070f1f3f7fff000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000f3f000000030f1f3f7f0103070f1f3f7fff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010700000000000f3f7f0000030f1f3f7fff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000001073f000000000f3f7fff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001070000000001073fff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000001077f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001

public theorem verify_4_10_7 : verify table_4_10_7 7 4 10 0 = true := by decide +kernel

public theorem start_4_10_7 : inG table_4_10_7 7 0 (7, 0, 0, 0) = true := by decide +kernel

/-- `K₄(10, 6) ≥ 8` (Kéri and Östergård 2003). -/
public theorem lower_4_10_6 : LowerBound 4 10 6 8 :=
  lowerBound_game rfl (by norm_num) verify_4_10_7 start_4_10_7

/-- Winning states for `q = 4`, `n = 9`, `M = 9`. -/
@[expose] public def table_4_9_9 : ℕ :=
  0x100000000000000000000004030000000000000000000100c070000000000000000040301c0f00000000000000100c0703c1f00000000000040301c0f07c3f000000000100c0703c1f0fc7f000000040301c0f07c3f1fcff0000100c0703c1f0fc7f3fdff0040301c0f07c3f1fcff7ffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100c0703c1f0fc7f000000040301c0f07c3f1fcff0000100c0703c1f0fc7f3fdff0040301c0f07c3f1fcff7ffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007f00000000000000007c3f1fcff0000100c0703c1f0fc7f3fdff0040301c0f07c3f1fcff7ffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000003cff0000000000000030fc7f3fdff0000001c0f07c3f1fcff7ffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007000000000000000000071fdff00000000000040f1fcff7ffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c1f00000000000000000c3f7ffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000000000000000000307cff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c1f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001

public theorem verify_4_9_9 : verify table_4_9_9 9 4 9 0 = true := by decide +kernel

public theorem start_4_9_9 : inG table_4_9_9 9 0 (9, 0, 0, 0) = true := by decide +kernel

/-- `K₄(9, 5) ≥ 10` (Haas, Halupczok and Schlage-Puchta 2009). -/
public theorem lower_4_9_5 : LowerBound 4 9 5 10 :=
  lowerBound_game rfl (by norm_num) verify_4_9_9 start_4_9_9

/-- Winning states for `q = 4`, `n = 11`, `M = 6`. -/
@[expose] public def table_4_11_6 : ℕ :=
  0x800000000020c00000000830e00000020c38f00000830e3cf80020c38f3efc0830e3cfbffe000000000000000000000000000000000000000000041871e00001061c79f00041871e7df81061c79f7ffc000000000000000000000000000000000000000000000003c000000c38f3e000830e3cfbf020c38f3efff80000000000000000000000000000000000000000000000008000000001e7c000061c79f7e041871e7dfff000000000000000000000000000000000000000000000000000000000004780000000f3efc0030e3cfbffe00000000000000000000000000000000000000000000000000000000000030000000023df80000079f7ffc000000000000000000000000000000000000000000000000000000000000000000000019f00000011efff8000000000000000000000000000000000000000000000000000000000000000000000000e00000000cfff0000000000000000000000000000000000000000000000000000000000000000000000000400000000077e0000000000000000000000000000000000000000000000000000000000000000000000000000000000023c000000000000000000000000000000000000000000000000000000000000000000000000000000000000180000000000000000000000000000000000000000000000000000000000000000000000000000000000001

public theorem verify_4_11_6 : verify table_4_11_6 6 4 11 0 = true := by decide +kernel

public theorem start_4_11_6 : inG table_4_11_6 6 0 (6, 0, 0, 0) = true := by decide +kernel

/-- `K₄(11, 7) ≥ 7`. -/
public theorem lower_4_11_7 : LowerBound 4 11 7 7 :=
  lowerBound_game rfl (by norm_num) verify_4_11_6 start_4_11_6

/-- Winning states for `q = 4`, `n = 7`, `M = 6` (codewords start at one agreement). -/
@[expose] public def table_4_7_6_k3 : ℕ :=
  0x800000000020c00000000830e00000020c38f00000830e3cf80020c38f3efc0830e3cfbffe000000000000000000000000000000000000000000041871e00001061c79f00041871e7df81061c79f7ffc000000000000000000000000000000000000000000000003c000000c38f3e000830e3cfbf020c38f3efff80000000000000000000000000000000000000000000000008000000001e7c000061c79f7e041871e7dfff000000000000000000000000000000000000000000000000000000000004780000000f3efc0030e3cfbffe00000000000000000000000000000000000000000000000000000000000030000000023df80000079f7ffc000000000000000000000000000000000000000000000000000000000000000000000019f00000011efff8000000000000000000000000000000000000000000000000000000000000000000000000e00000000cfff

public theorem verify_4_7_6_k3 : verify table_4_7_6_k3 6 4 7 0 = true := by decide +kernel

public theorem start_4_7_6_k3 : inG table_4_7_6_k3 6 0 (0, 6, 0, 0) = true := by decide +kernel

/-- `K₄(7, 4) ≥ 7`. -/
public theorem lower_4_7_4 : LowerBound 4 7 4 7 :=
  lowerBound_game3 rfl (by norm_num) verify_4_7_6_k3 start_4_7_6_k3

/-- Winning states for `q = 5`, `n = 9`, `M = 7` (codewords start at one agreement). -/
@[expose] public def table_5_9_7_k3 : ℕ :=
  0x100000000000001030000000000010307000000000103070f0000000103070f1f00000103070f1f3f000103070f1f3f7f0103070f1f3f7fff000000000000000000000000000000000000000000000000000000000103070f0000000103070f1f00000103070f1f3f000103070f1f3f7f0103070f1f3f7fff000000000000000000000000000000000000000000000000000000000000000f0000000003070f1f00000103070f1f3f000103070f1f3f7f0103070f1f3f7fff00000000000000000000000000000000000000000000000000000000000000010000000000000f1f00000003070f1f3f000103070f1f3f7f0103070f1f3f7fff0000000000000000000000000000000000000000000000000000000000000000000000000000010f00000000000f1f3f000003070f1f3f7f0103070f1f3f7fff000000000000000000000000000000000000000000000000000000000000000000000000000000030000000000010f3f000000000f1f3f7f0003070f1f3f7fff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031f00000000010f3f7f0000000f1f3f7fff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000070000000000031f7f000000010f3f7fff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000073f00000000031f7fff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010f0000000000073fff

public theorem verify_5_9_7_k3 : verify table_5_9_7_k3 7 5 9 0 = true := by decide +kernel

public theorem start_5_9_7_k3 : inG table_5_9_7_k3 7 0 (0, 7, 0, 0) = true := by decide +kernel

/-- `K₅(9, 6) ≥ 8`. -/
public theorem lower_5_9_6 : LowerBound 5 9 6 8 :=
  lowerBound_game3 rfl (by norm_num) verify_5_9_7_k3 start_5_9_7_k3

end LeapsInBounds.Proofs.QaryCoveringGame
