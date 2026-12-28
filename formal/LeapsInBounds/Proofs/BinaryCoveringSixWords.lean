module

public import LeapsInBounds.Statements.CoveringCode
import Mathlib.Tactic

/-!
# Six binary words leave a word at distance `R + 1` in length `2R + 3`

`K₂(2R + 3, R) = 7` for `R ≥ 1` (G. D. Cohen, A. C. Lobstein and N. J. A. Sloane,
*Further results on the covering radius of codes*, IEEE Trans. Inform. Theory 32
(1986) 680–694; `K₂(5, 1) = 7` goes back to Taussky and Todd, 1948). This module
proves the lower half for every `n ≥ 2R + 3`: a binary code with at most six
words has covering radius at least `⌊(n - 1) / 2⌋`.

Write `+1` where a word `x` agrees with a codeword and `-1` where it differs; on
an odd number `m` of coordinates `x` is at distance at least `(m - 1) / 2` from a
codeword exactly when this *score* is at most `1`.

* **Cancelling coordinate pairs.** Two coordinates on which the six codewords
  show at most three of the four patterns `00, 01, 10, 11` can be given an unused
  pattern: every codeword scores at most `0` there. Removing such pairs one at a
  time (induction on the number of coordinates) leaves an odd set of coordinates
  whose columns pairwise show all four patterns.
* **The pairwise-crossing remainder.** Normalize each column so that codeword 0
  reads `0`; the column becomes a subset of the other five codewords (`Col`).
  Columns showing all four patterns pairwise are distinct, so the remainder is a
  family of such subsets that pairwise "cross". `chk` enumerates every family of
  pairwise crossing columns (cliques of the crossing relation among the 32
  normalized columns; the largest has 10 members) and, for each one of odd size,
  finds by search a choice of bits giving every codeword score at most `1`. The
  enumeration is checked once by the kernel (`decide +kernel`, plain recursion
  over lists of booleans; no `native_decide`).

The reduction is the standard one for small codes (a code whose coordinates are
not "2-surjective" can be shortened by two coordinates; compare G. Kéri and
P. R. J. Östergård, *The number of inequivalent (2R+3,7)R optimal covering codes*,
J. Integer Seq. 9 (2006), Article 06.4.7). The finite check replaces the
classification of 2-surjective codes.

Written by AI agents (Claude) for the covering-code run of 2026-12-27.
-/

namespace LeapsInBounds.Proofs.BinaryCoveringSixWords

open LeapsInBounds.CoveringCode Finset

/-! ## Normalized columns and the finite check -/

/-- A column of a six-word code, normalized so that codeword 0 reads `false`:
component `i` (`i = 0, …, 4`) says whether codeword `i + 1` differs there from
codeword 0. -/
public abbrev Col := Bool × Bool × Bool × Bool × Bool

/-- The bit of codeword `r` in a normalized column. -/
@[expose] public def bit (a : Col) : ℕ → Bool
  | 1 => a.1
  | 2 => a.2.1
  | 3 => a.2.2.1
  | 4 => a.2.2.2.1
  | 5 => a.2.2.2.2
  | _ => false

/-- Two normalized columns *cross* when the six codewords show all four
patterns on them (codeword 0 always shows `00`). -/
@[expose] public def cross (a b : Col) : Bool :=
  ((a.1 && b.1) || (a.2.1 && b.2.1) || (a.2.2.1 && b.2.2.1) || (a.2.2.2.1 && b.2.2.2.1) ||
      (a.2.2.2.2 && b.2.2.2.2)) &&
    ((a.1 && !b.1) || (a.2.1 && !b.2.1) || (a.2.2.1 && !b.2.2.1) ||
      (a.2.2.2.1 && !b.2.2.2.1) || (a.2.2.2.2 && !b.2.2.2.2)) &&
    ((!a.1 && b.1) || (!a.2.1 && b.2.1) || (!a.2.2.1 && b.2.2.1) ||
      (!a.2.2.2.1 && b.2.2.2.1) || (!a.2.2.2.2 && b.2.2.2.2))

/-- All 32 normalized columns. -/
@[expose] public def allCols : List Col :=
  [(false, false, false, false, false), (false, false, false, false, true), (false, false, false, true, false), (false, false, false, true, true),
    (false, false, true, false, false), (false, false, true, false, true), (false, false, true, true, false), (false, false, true, true, true),
    (false, true, false, false, false), (false, true, false, false, true), (false, true, false, true, false), (false, true, false, true, true),
    (false, true, true, false, false), (false, true, true, false, true), (false, true, true, true, false), (false, true, true, true, true),
    (true, false, false, false, false), (true, false, false, false, true), (true, false, false, true, false), (true, false, false, true, true),
    (true, false, true, false, false), (true, false, true, false, true), (true, false, true, true, false), (true, false, true, true, true),
    (true, true, false, false, false), (true, true, false, false, true), (true, true, false, true, false), (true, true, false, true, true),
    (true, true, true, false, false), (true, true, true, false, true), (true, true, true, true, false), (true, true, true, true, true)]

/-- How many columns of `L` agree with the chosen bits `yl` for codeword `r`. -/
@[expose] public def agree (r : ℕ) : List Col → List Bool → ℕ
  | a :: L, b :: yl => (if b = bit a r then 1 else 0) + agree r L yl
  | _, _ => 0

/-- The chosen bits `yl` give every codeword score at most `1` on `L`. -/
@[expose] public def goodY (L : List Col) (yl : List Bool) : Bool :=
  [0, 1, 2, 3, 4, 5].all fun r => decide (2 * agree r L yl ≤ L.length + 1)

/-- All lists of `k` bits. -/
@[expose] public def assigns : ℕ → List (List Bool)
  | 0 => [[]]
  | k + 1 => (assigns k).map (true :: ·) ++ (assigns k).map (false :: ·)

/-- A family passes if it has even size or some choice of bits is good. -/
@[expose] public def leaf (L : List Col) : Bool :=
  L.length % 2 == 0 || (assigns L.length).any (goodY L)

/-- Enumerate the pairwise crossing families: `chk ch cs` checks every family
`S.reverse ++ ch` with `S` a sublist of `cs` crossing itself and `ch`. -/
@[expose] public def chk (ch : List Col) : List Col → Bool
  | [] => leaf ch
  | c :: cs => chk ch cs && (!(ch.all (cross c)) || chk (c :: ch) cs)

/-- The kernel runs the whole enumeration once. -/
public theorem chk_all : chk [] allCols = true := by decide +kernel

/-! ## Soundness of the enumeration -/

public theorem cross_self : ∀ a : Col, cross a a = false := by decide +kernel

public theorem cross_comm : ∀ a b : Col, cross a b = cross b a := by decide +kernel

/-- Non-crossing columns leave one of the four patterns unused. -/
public theorem missing : ∀ a b : Col, cross a b = false →
    ∃ p q : Bool, ∀ r : Fin 6, ¬ (bit a r.val = p ∧ bit b r.val = q) := by decide +kernel

public theorem mem_allCols : ∀ a : Col, a ∈ allCols := by decide +kernel

public theorem nodup_allCols : allCols.Nodup := by decide +kernel

/-- The bits `yl`, read as a function on the columns of `L`. -/
@[expose] public def mkY : List Col → List Bool → Col → Bool
  | a :: L, b :: yl, c => if c = a then b else mkY L yl c
  | _, _, _ => false

public theorem sum_mkY (r : ℕ) : ∀ (L : List Col) (yl : List Bool), L.Nodup → yl.length = L.length →
    (L.map fun a => if mkY L yl a = bit a r then (1 : ℤ) else -1).sum =
      2 * (agree r L yl : ℤ) - L.length
  | [], [], _, _ => by simp [agree]
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | a :: L, b :: yl, hnd, hlen => by
    have ha : a ∉ L := (List.nodup_cons.mp hnd).1
    have ih := sum_mkY r L yl (List.nodup_cons.mp hnd).2 (by simpa using hlen)
    have hmap : (L.map fun c => if mkY (a :: L) (b :: yl) c = bit c r then (1 : ℤ) else -1) =
        L.map fun c => if mkY L yl c = bit c r then (1 : ℤ) else -1 := by
      apply List.map_congr_left
      intro c hc
      have hca : c ≠ a := fun h => ha (h ▸ hc)
      simp [mkY, hca]
    rw [List.map_cons, List.sum_cons, hmap, ih]
    have hhead : mkY (a :: L) (b :: yl) a = b := by simp [mkY]
    rw [hhead]
    simp only [agree, List.length_cons]
    split_ifs <;> push_cast <;> ring

public theorem assigns_length : ∀ (k : ℕ), ∀ yl ∈ assigns k, yl.length = k
  | 0 => by simp [assigns]
  | k + 1 => by
    intro yl h
    simp only [assigns, List.mem_append, List.mem_map] at h
    rcases h with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ <;> simp [assigns_length k a ha]

public theorem leaf_sound (L : List Col) (h : leaf L = true) (hodd : L.length % 2 = 1)
    (hnd : L.Nodup) : ∃ y : Col → Bool, ∀ r : Fin 6,
      (L.map fun a => if y a = bit a r.val then (1 : ℤ) else -1).sum ≤ 1 := by
  simp only [leaf, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at h
  rcases h with h | ⟨yl, hyl, hg⟩
  · omega
  · refine ⟨mkY L yl, fun r => ?_⟩
    rw [sum_mkY r.val L yl hnd (assigns_length _ yl hyl)]
    simp only [goodY, List.all_eq_true, decide_eq_true_eq] at hg
    have := hg r.val (by fin_cases r <;> simp)
    omega

public theorem chk_sound : ∀ (cs ch : List Col), chk ch cs = true → ∀ S : List Col, S.Sublist cs →
    S.Pairwise (fun a b => cross a b = true) → (∀ a ∈ S, ∀ b ∈ ch, cross a b = true) →
    leaf (S.reverse ++ ch) = true
  | [], ch, h, S, hS, _, _ => by
    rw [List.sublist_nil.mp hS]
    simpa [chk] using h
  | c :: cs, ch, h, S, hS, hP, hX => by
    simp only [chk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    cases hS with
    | cons _ hS' => exact chk_sound cs ch h.1 S hS' hP hX
    | cons_cons _ hS' =>
      rename_i S'
      have hc : ch.all (cross c) = true :=
        List.all_eq_true.mpr fun b hb => hX c List.mem_cons_self b hb
      have h2 : chk (c :: ch) cs = true := by
        rcases h.2 with h' | h'
        · rw [hc] at h'
          exact absurd h' (by decide)
        · exact h'
      have hP' := List.pairwise_cons.mp hP
      have := chk_sound cs (c :: ch) h2 S' hS' hP'.2 (by
        intro a ha b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · rw [cross_comm]
          exact hP'.1 a ha
        · exact hX a (List.mem_cons_of_mem _ ha) b hb)
      simpa [List.reverse_cons, List.append_assoc] using this

/-- Every odd family of pairwise crossing normalized columns admits bits giving
every codeword score at most `1`. -/
public theorem family_good (F : Finset Col) (hF : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → cross a b = true)
    (hodd : F.card % 2 = 1) : ∃ y : Col → Bool, ∀ r : Fin 6,
      ∑ a ∈ F, (if y a = bit a r.val then (1 : ℤ) else -1) ≤ 1 := by
  classical
  set S := allCols.filter (fun a => decide (a ∈ F)) with hSdef
  have hSnd : S.Nodup := nodup_allCols.filter _
  have hSmem : ∀ a, a ∈ S ↔ a ∈ F := by
    intro a
    simp [S, mem_allCols a]
  have hSP : S.Pairwise (fun a b => cross a b = true) :=
    hSnd.pairwise_of_forall_ne fun a ha b hb hab => hF a ((hSmem a).1 ha) b ((hSmem b).1 hb) hab
  have hleaf := chk_sound allCols [] chk_all S List.filter_sublist hSP (by simp)
  rw [List.append_nil] at hleaf
  have hF' : F = S.reverse.toFinset := by
    ext a
    simp [hSmem]
  have hrnd : S.reverse.Nodup := List.nodup_reverse.mpr hSnd
  have hlen : S.reverse.length = F.card := by
    rw [hF', List.toFinset_card_of_nodup hrnd]
  obtain ⟨y, hy⟩ := leaf_sound S.reverse hleaf (by rw [hlen]; exact hodd) hrnd
  refine ⟨y, fun r => ?_⟩
  rw [hF', List.sum_toFinset _ hrnd]
  exact hy r

/-! ## From codes to normalized columns -/

section Rows

variable {ι : Type*} [DecidableEq ι] (w : Fin 6 → ι → Fin 2)

/-- The normalized column of the six words `w` at coordinate `j`. -/
@[expose] public def nc (j : ι) : Col :=
  (decide (w 1 j ≠ w 0 j), decide (w 2 j ≠ w 0 j), decide (w 3 j ≠ w 0 j),
    decide (w 4 j ≠ w 0 j), decide (w 5 j ≠ w 0 j))

/-- The symbol equal to `v` (bit `false`) or different from it (bit `true`). -/
@[expose] public def pick (b : Bool) (v : Fin 2) : Fin 2 := if b then v + 1 else v

set_option linter.unnecessarySimpa false in
omit [DecidableEq ι] in
public theorem pick_eq_iff (b : Bool) (j : ι) (r : Fin 6) :
    pick b (w 0 j) = w r j ↔ b = bit (nc w j) r.val := by
  have key : ∀ u v : Fin 2, ∀ b : Bool, ((if b then u + 1 else u) = v ↔ b = decide (v ≠ u)) := by
    decide
  have := key (w 0 j) (w r j) b
  fin_cases r <;> simp only [pick, nc, bit] at this ⊢ <;> simpa using this

/-- `+1` per agreement and `-1` per disagreement of `x` with word `r` on `s`. -/
@[expose] public def score (r : Fin 6) (s : Finset ι) (x : ι → Fin 2) : ℤ :=
  ∑ j ∈ s, if x j = w r j then 1 else -1

omit [DecidableEq ι] in
public theorem score_eq (r : Fin 6) (s : Finset ι) (x : ι → Fin 2) :
    score w r s x = (s.card : ℤ) - 2 * ((s.filter fun j => x j ≠ w r j).card : ℤ) := by
  unfold score
  rw [sum_ite]
  simp only [sum_const, nsmul_eq_mul, mul_one, mul_neg, ne_eq]
  have := card_filter_add_card_filter_not (s := s) (fun j => x j = w r j)
  have h' : ((s.filter fun j => x j = w r j).card : ℤ) + ((s.filter fun j => ¬ x j = w r j).card : ℤ) =
      (s.card : ℤ) := by exact_mod_cast this
  linarith

/-- The pairwise crossing case. -/
public theorem caseB (s : Finset ι) (hodd : s.card % 2 = 1)
    (hB : ∀ j ∈ s, ∀ j' ∈ s, j ≠ j' → cross (nc w j) (nc w j') = true) :
    ∃ x : ι → Fin 2, ∀ r, score w r s x ≤ 1 := by
  have hinj : Set.InjOn (nc w) s := by
    intro j hj j' hj' he
    by_contra hne
    have := hB j hj j' hj' hne
    rw [he, cross_self] at this
    exact Bool.false_ne_true this
  have hFc : (s.image (nc w)).card = s.card := card_image_of_injOn hinj
  have hF : ∀ a ∈ s.image (nc w), ∀ b ∈ s.image (nc w), a ≠ b → cross a b = true := by
    intro a ha b hb hab
    obtain ⟨j, hj, rfl⟩ := mem_image.mp ha
    obtain ⟨j', hj', rfl⟩ := mem_image.mp hb
    exact hB j hj j' hj' (fun h => hab (h ▸ rfl))
  obtain ⟨y, hy⟩ := family_good (s.image (nc w)) hF (by rw [hFc]; exact hodd)
  refine ⟨fun j => pick (y (nc w j)) (w 0 j), fun r => ?_⟩
  have h : score w r s (fun j => pick (y (nc w j)) (w 0 j)) =
      ∑ a ∈ s.image (nc w), (if y a = bit a r.val then (1 : ℤ) else -1) := by
    rw [sum_image hinj]
    unfold score
    refine sum_congr rfl fun j _ => ?_
    simp only [pick_eq_iff]
  rw [h]
  exact hy r

/-- Six words and an odd set `s` of `2k + 1` coordinates: some `x` scores at most
`1` against every word on `s`. -/
public theorem exists_good : ∀ (k : ℕ) (s : Finset ι), s.card = 2 * k + 1 →
    ∃ x : ι → Fin 2, ∀ r, score w r s x ≤ 1 := by
  intro k
  induction k with
  | zero =>
    intro s hs
    by_cases hA : ∃ j ∈ s, ∃ j' ∈ s, j ≠ j' ∧ cross (nc w j) (nc w j') = false
    · exfalso
      obtain ⟨j, hj, j', hj', hne, -⟩ := hA
      exact hne (Finset.card_le_one.mp (by omega) j hj j' hj')
    · push Not at hA
      exact caseB w s (by omega) fun j hj j' hj' hne => by simpa using hA j hj j' hj' hne
  | succ k ih =>
    intro s hs
    by_cases hA : ∃ j ∈ s, ∃ j' ∈ s, j ≠ j' ∧ cross (nc w j) (nc w j') = false
    · obtain ⟨j, hj, j', hj', hne, hc⟩ := hA
      obtain ⟨p, q, hpq⟩ := missing _ _ hc
      have hj'e : j' ∈ s.erase j := mem_erase.mpr ⟨hne.symm, hj'⟩
      have hcard : ((s.erase j).erase j').card = 2 * k + 1 := by
        rw [card_erase_of_mem hj'e, card_erase_of_mem hj]
        omega
      obtain ⟨x', hx'⟩ := ih _ hcard
      let x : ι → Fin 2 := fun i =>
        if i = j then pick p (w 0 j) else if i = j' then pick q (w 0 j') else x' i
      refine ⟨x, fun r => ?_⟩
      have hxj : x j = pick p (w 0 j) := by simp [x]
      have hxj' : x j' = pick q (w 0 j') := by simp [x, hne.symm]
      have hrest : score w r ((s.erase j).erase j') x = score w r ((s.erase j).erase j') x' := by
        apply sum_congr rfl
        intro i hi
        have hi1 : i ≠ j' := (mem_erase.mp hi).1
        have hi2 : i ≠ j := (mem_erase.mp (mem_erase.mp hi).2).1
        simp [x, hi1, hi2]
      have hsplit : score w r s x = (if x j = w r j then 1 else -1) +
          ((if x j' = w r j' then 1 else -1) + score w r ((s.erase j).erase j') x) := by
        unfold score
        rw [← add_sum_erase s _ hj, ← add_sum_erase (s.erase j) _ hj'e]
      rw [hsplit, hrest, hxj, hxj']
      have h0 := hx' r
      have h3 := hpq r
      simp only [pick_eq_iff]
      split_ifs with h1 h2 h2
      · exact absurd ⟨h1.symm, h2.symm⟩ h3
      · linarith
      · linarith
      · linarith
    · push Not at hA
      exact caseB w s (by omega) fun j hj j' hj' hne => by simpa using hA j hj j' hj' hne

end Rows

/-! ## The bound -/

/-- A binary code of length `n ≥ 2R + 3` and covering radius `R` has at least
seven words. -/
public theorem lowerBound_seven {n R : ℕ} (h : 2 * R + 3 ≤ n) : LowerBound 2 n R 7 := by
  intro C hC
  by_contra hlt
  have hle : C.card ≤ 6 := by omega
  obtain ⟨c0, hc0⟩ : C.Nonempty := by
    obtain ⟨c, hc, -⟩ := hC (fun _ => 0)
    exact ⟨c, hc⟩
  have hlen : C.toList.length ≤ 6 := by rw [Finset.length_toList]; exact hle
  let w : Fin 6 → Fin n → Fin 2 := fun r => C.toList.getD r.val c0
  have hw : ∀ c ∈ C, ∃ r : Fin 6, w r = c := by
    intro c hc
    obtain ⟨i, hi, hci⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hc)
    exact ⟨⟨i, by omega⟩, by
      simp only [w, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, hci]⟩
  let s : Finset (Fin n) := (univ : Finset (Fin (2 * R + 3))).map (Fin.castLEEmb h)
  have hs : s.card = 2 * (R + 1) + 1 := by
    simp [s]
    ring
  obtain ⟨x, hx⟩ := exists_good w (R + 1) s hs
  obtain ⟨c, hc, hd⟩ := hC x
  obtain ⟨r, rfl⟩ := hw c hc
  have h1 := hx r
  rw [score_eq, hs] at h1
  have h2 : (s.filter fun j => x j ≠ w r j).card ≤ hammingDist x (w r) := by
    unfold hammingDist
    apply card_le_card
    intro j hj
    simp only [mem_filter] at hj ⊢
    exact ⟨mem_univ _, hj.2⟩
  push_cast at h1
  omega

/-! ## Instances -/

/-- `K₂(5, 1) ≥ 7` (Taussky and Todd, 1948). -/
public theorem lower_5_1 : LowerBound 2 5 1 7 := lowerBound_seven (by norm_num)
/-- `K₂(7, 2) ≥ 7`. -/
public theorem lower_7_2 : LowerBound 2 7 2 7 := lowerBound_seven (by norm_num)
/-- `K₂(9, 3) ≥ 7`. -/
public theorem lower_9_3 : LowerBound 2 9 3 7 := lowerBound_seven (by norm_num)
/-- `K₂(11, 4) ≥ 7`. -/
public theorem lower_11_4 : LowerBound 2 11 4 7 := lowerBound_seven (by norm_num)
/-- `K₂(13, 5) ≥ 7`. -/
public theorem lower_13_5 : LowerBound 2 13 5 7 := lowerBound_seven (by norm_num)
/-- `K₂(15, 6) ≥ 7`. -/
public theorem lower_15_6 : LowerBound 2 15 6 7 := lowerBound_seven (by norm_num)
/-- `K₂(17, 7) ≥ 7`. -/
public theorem lower_17_7 : LowerBound 2 17 7 7 := lowerBound_seven (by norm_num)
/-- `K₂(19, 8) ≥ 7`. -/
public theorem lower_19_8 : LowerBound 2 19 8 7 := lowerBound_seven (by norm_num)
/-- `K₂(21, 9) ≥ 7`. -/
public theorem lower_21_9 : LowerBound 2 21 9 7 := lowerBound_seven (by norm_num)
/-- `K₂(12, 4) ≥ 7`. -/
public theorem lower_12_4 : LowerBound 2 12 4 7 := lowerBound_seven (by norm_num)
/-- `K₂(14, 5) ≥ 7`. -/
public theorem lower_14_5 : LowerBound 2 14 5 7 := lowerBound_seven (by norm_num)
/-- `K₂(16, 6) ≥ 7`. -/
public theorem lower_16_6 : LowerBound 2 16 6 7 := lowerBound_seven (by norm_num)
/-- `K₂(18, 7) ≥ 7`. -/
public theorem lower_18_7 : LowerBound 2 18 7 7 := lowerBound_seven (by norm_num)
/-- `K₂(20, 8) ≥ 7`. -/
public theorem lower_20_8 : LowerBound 2 20 8 7 := lowerBound_seven (by norm_num)
/-- `K₂(22, 9) ≥ 7`. -/
public theorem lower_22_9 : LowerBound 2 22 9 7 := lowerBound_seven (by norm_num)

end LeapsInBounds.Proofs.BinaryCoveringSixWords
