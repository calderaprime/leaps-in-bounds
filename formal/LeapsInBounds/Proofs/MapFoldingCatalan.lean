module

public import LeapsInBounds.Statements.Folding
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Data.Fintype.EquivFin
import LeapsInBounds.Proofs.StampFoldingSmall
import LeapsInBounds.Proofs.StampFoldingCount

/-!
# Two Dyck words for a rectangular folding

The reconstruction of the two noncrossing matchings adapts the private
lemmas in MapFoldingArcs.lean (xgbtxy and OpenAI Codex, PR #518, MIT,
see LICENSE). The family notes suggest exploiting fixed opening counts.
Here we use the stronger prefix condition on every initial segment.

Record the first-column set and its relative order as a strip folding,
then the unordered last-column set disjoint from the first.
These determine the active levels of both matchings. A closing arc always
pairs with a distinct earlier opening. On each active domain the resulting
Dyck word determines the matching by noncrossing. Alternating the two
matchings from each start recovers the row. Other constraints can only
decrease the number of stacks.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.MapFoldingCatalan

variable {k : ℕ}

/-- Inject occurrences of one letter into occurrences of another by matching
the corresponding levels. -/
private theorem step_count_le (l : List (Fin k)) (hl : l.Nodup)
    (step : Fin k → DyckStep) (f : Fin k → Fin k) (hf : Function.Injective f)
    (u v : DyckStep) (h : ∀ x ∈ l, step x = u → f x ∈ l ∧ step (f x) = v) :
    (l.map step).count u ≤ (l.map step).count v := by
  have card (w : DyckStep) : (l.map step).count w =
      (l.filter (fun x => step x == w)).toFinset.card := by
    rw [List.toFinset_card_of_nodup (hl.filter _), List.count_eq_countP, List.countP_map,
      List.countP_eq_length_filter]
    rfl
  rw [card, card]
  apply Finset.card_le_card_of_injOn f _ hf.injOn
  intro x hx
  simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter, beq_iff_eq] at hx ⊢
  exact h x hx.1 hx.2

/-- In a sorted list every prefix containing an element also contains any
smaller element of the list. -/
private theorem earlier_in_prefix (l : List (Fin k)) (hl : l.Pairwise (· ≤ ·))
    (i : ℕ) {x y : Fin k} (hx : x ∈ l.take i) (hy : y ∈ l) (h : y < x) :
    y ∈ l.take i := by
  rw [← List.take_append_drop i l, List.mem_append] at hy
  rcases hy with h' | h'
  · exact h'
  rw [← List.take_append_drop i l, List.pairwise_append] at hl
  exact (not_le_of_gt h (hl.2.2 x hx y h')).elim

/-- Read the nonfixed levels of an involution in increasing order. A level
below its partner opens a pair. Every closing in a prefix has a distinct
opening in that prefix, and on the whole list there is a bijection. -/
private noncomputable def matchingWord (D : Finset (Fin k)) (f : Fin k → Fin k)
    (inv : Function.Involutive f) (active : ∀ x, x ∈ D ↔ f x ≠ x) : DyckWord := by
  let l := D.sort (· ≤ ·)
  let step := fun x => if x < f x then DyckStep.U else DyckStep.D
  have nd : l.Nodup := D.sort_nodup _
  have mem (x : Fin k) : x ∈ l ↔ f x ≠ x := (Finset.mem_sort _).trans (active x)
  have mate_mem (x : Fin k) (hx : x ∈ l) : f x ∈ l := by
    rw [mem, inv]
    exact ((mem x).mp hx).symm
  have close (x : Fin k) (hx : x ∈ l) (e : step x = DyckStep.D) :
      f x < x ∧ step (f x) = DyckStep.U := by
    have h : f x < x := lt_of_le_of_ne (by simpa [step] using e) ((mem x).mp hx)
    exact ⟨h, by simp [step, inv x, h]⟩
  refine ⟨l.map step, le_antisymm ?_ ?_, ?_⟩
  · apply step_count_le l nd step f inv.injective
    intro x hx e
    have h : x < f x := by simpa [step] using e
    exact ⟨mate_mem x hx, by simp [step, inv x, not_lt_of_ge h.le]⟩
  · apply step_count_le l nd step f inv.injective
    exact fun x hx e => ⟨mate_mem x hx, (close x hx e).2⟩
  · intro i
    rw [← List.map_take]
    apply step_count_le _ (nd.sublist (List.take_sublist i l)) step f inv.injective
    intro x hx e
    have h := List.mem_of_mem_take hx
    obtain ⟨lt, up⟩ := close x h e
    exact ⟨earlier_in_prefix l (D.pairwise_sort _) i hx (mate_mem x h) lt, up⟩

open Folding

variable {k m n : ℕ}

/-- Exclude interlaced arcs, reading from a closing and an opening. -/
private def Nested (f : Fin k → Fin k) : Prop :=
  ∀ x y, f x < y → y < x → x < f y → False

/-- Suppose two matchings close at x but the first reaches farther back.
The second's opening y must be matched strictly inside the first arc in
the first matching. Thus the matchings already differ at an earlier close. -/
private theorem earlier {f g : Fin k → Fin k} (hf : Function.Involutive f)
    (hg : Function.Involutive g) (nf : Nested f)
    (op : ∀ i, i < g i → i < f i) (x : Fin k) (lt : f x < g x) (cl : g x < x)
    (agree : ∀ i, i < x → f i < i → f i = g i) : False := by
  have h : g x < f (g x) := op _ (by rwa [hg])
  have inner : f (g x) < x := by
    rcases lt_trichotomy (f (g x)) x with hl | he | hr
    · exact hl
    · have e := congrArg f he
      rw [hf] at e
      exact ((ne_of_lt lt) e.symm).elim
    · exact (nf x (g x) lt cl hr).elim
  have e := agree _ inner (by rwa [hf])
  rw [hf] at e
  have := congrArg g e
  rw [hg, hg] at this
  exact (ne_of_lt inner) this.symm

/-- In a noncrossing partial matching the openings and the unmatched levels
determine all the pairs. Model an unmatched level by a fixed point. -/
private theorem unique_matching {f g : Fin k → Fin k} (hf : Function.Involutive f)
    (hg : Function.Involutive g) (nf : Nested f) (ng : Nested g)
    (op : ∀ i, i < f i ↔ i < g i) (fix : ∀ i, f i = i ↔ g i = i) : f = g := by
  have cl : ∀ i, f i < i ↔ g i < i := by
    intro i
    have ho := op i
    have he := fix i
    omega
  have same (x : Fin k) : f x < x → f x = g x := by
    induction x using WellFoundedLT.induction with
    | ind x ih =>
      intro fx
      have gx := (cl x).mp fx
      rcases lt_trichotomy (f x) (g x) with h | h | h
      · exact (earlier hf hg nf (fun i => (op i).mpr) x h gx ih).elim
      · exact h
      · exact (earlier hg hf ng (fun i => (op i).mp) x h fx
          (fun i hi gi => (ih i hi ((cl i).mpr gi)).symm)).elim
  funext x
  rcases lt_trichotomy (f x) x with h | h | h
  · exact same x h
  · exact h.trans ((fix x).mp h).symm
  · have e := same (f x) (by rwa [hf])
    rw [hf] at e
    exact (congrArg g e).trans (hg _) |>.symm

/-- Follow the horizontal crease of parity p, staying put if there is none. -/
private def step (p : Fin 2) (j : Fin (n + 1)) : Fin (n + 1) :=
  if j.val % 2 = p.val then
    if h : j.val < n then ⟨j.val + 1, by omega⟩ else j
  else ⟨j.val - 1, by omega⟩

private theorem step_twice (p : Fin 2) : Function.Involutive (step (n := n) p) := by
  intro j
  apply Fin.ext
  unfold step
  split_ifs <;> simp only at * <;> omega

private theorem step_fixed (p : Fin 2) (j : Fin (n + 1)) :
    step p j = j ↔ (j = 0 ∧ 0 ≠ p.val) ∨ (j = Fin.last n ∧ n % 2 = p.val) := by
  unfold step
  split_ifs <;> simp only [Fin.ext_iff, Fin.val_zero, Fin.val_last, true_iff] at * <;> omega

private theorem step_dir (p : Fin 2) (j : Fin (n + 1)) (h : step p j ≠ j) :
    (j.val % 2 = p.val ∧ (step p j).val = j.val + 1) ∨
    ((step p j).val % 2 = p.val ∧ j.val = (step p j).val + 1) := by
  unfold step at *
  split_ifs at *
  · exact Or.inl ⟨by assumption, rfl⟩
  · exact (h rfl).elim
  · right
    change (j.val - 1) % 2 = p.val ∧ j.val = j.val - 1 + 1
    have hj : 0 < j.val := by
      by_contra hz
      apply h
      apply Fin.ext
      change j.val - 1 = j.val
      omega
    clear h
    omega

private abbrev Stack (m n : ℕ) := Fin m × Fin (n + 1) ≃ Fin (m * (n + 1))

private def mate (s : Stack m n) (p : Fin 2) (x : Fin (m * (n + 1))) :=
  s ((s.symm x).1, step p (s.symm x).2)

private theorem mate_twice (s : Stack m n) (p : Fin 2) :
    Function.Involutive (mate s p) := by
  intro x
  simp [mate, step_twice p _]

private theorem mate_cell (s : Stack m n) (p : Fin 2) (a : Fin m × Fin (n + 1)) :
    mate s p (s a) = s (a.1, step p a.2) := by
  simp [mate]

private theorem nested_mate {s : Stack m n} (hs : IsFolding s) (p : Fin 2) :
    Nested (mate s p) := by
  intro x y
  obtain ⟨a, rfl⟩ := s.surjective x
  obtain ⟨b, rfl⟩ := s.surjective y
  rw [mate_cell, mate_cell]
  intro h₁ h₂ h₃
  let a' := (a.1, step p a.2)
  let b' := (b.1, step p b.2)
  have ha : step p a.2 ≠ a.2 := by
    intro e
    rw [e, Prod.mk.eta] at h₁
    exact (lt_asymm h₁ h₂)
  have hb : step p b.2 ≠ b.2 := by
    intro e
    rw [e, Prod.mk.eta] at h₃
    exact (lt_asymm h₂ h₃)
  change s a' < s b at h₁
  change s a < s b' at h₃
  rcases step_dir p a.2 ha with ⟨pa, ea⟩ | ⟨pa, ea⟩ <;>
    rcases step_dir p b.2 hb with ⟨pb, eb⟩ | ⟨pb, eb⟩
  · apply hs.2 a a' b b' ea rfl eb rfl (pa.trans pb.symm)
    unfold Cross
    omega
  · apply hs.2 a a' b' b ea rfl eb rfl (pa.trans pb.symm)
    unfold Cross
    omega
  · apply hs.2 a' a b b' ea rfl eb rfl (pa.trans pb.symm)
    unfold Cross
    omega
  · apply hs.2 a' a b' b ea rfl eb rfl (pa.trans pb.symm)
    unfold Cross
    omega

private def starts (s : Stack m n) : Fin m ↪ Fin (m * (n + 1)) where
  toFun i := s (i, 0)
  inj' _ _ e := congrArg Prod.fst (s.injective e)

private def ends (s : Stack m n) : {t : Finset (Fin (m * (n + 1))) // t.card = m} :=
  ⟨Finset.univ.image (fun i => s (i, Fin.last n)), by
    rw [Finset.card_image_of_injective _ (fun _ _ e => congrArg Prod.fst (s.injective e))]
    simp⟩

private theorem fixed_levels (s : Stack m n) (p : Fin 2) (x : Fin (m * (n + 1))) :
    mate s p x = x ↔ ((∃ i, starts s i = x) ∧ 0 ≠ p.val) ∨
      (x ∈ (ends s).val ∧ n % 2 = p.val) := by
  obtain ⟨a, rfl⟩ := s.surjective x
  rw [mate_cell, s.injective.eq_iff, Prod.ext_iff, and_iff_right rfl, step_fixed]
  have first (i : Fin m) : starts s i = s (i, 0) := rfl
  simp [first, ends, s.injective.eq_iff, Prod.ext_iff, eq_comm]

/-- Number an arbitrary finite domain before storing a subset of it. -/
private noncomputable def indexSet {D : Finset (Fin n)} (hd : D.card = k) :
    ↥D ≃ Fin k :=
  Fintype.equivFinOfCardEq (by simpa using hd)

private noncomputable def packed {D : Finset (Fin n)} (hd : D.card = k)
    (A : Finset (Fin n)) (ha : A ⊆ D) : Finset (Fin k) :=
  A.attach.image (fun i => indexSet hd ⟨i.val, ha i.property⟩)

private theorem card_packed {D : Finset (Fin n)} (hd : D.card = k)
    (A : Finset (Fin n)) (ha : A ⊆ D) : (packed hd A ha).card = A.card := by
  unfold packed
  rw [Finset.card_image_of_injective, Finset.card_attach]
  exact fun _ _ e => Subtype.ext (congrArg (fun i : ↥D => i.val) ((indexSet hd).injective e))

private theorem packed_inj {D E A B : Finset (Fin n)} {hd : D.card = k}
    {he : E.card = k} {ha : A ⊆ D} {hb : B ⊆ E}
    (eq : D = E) (h : packed hd A ha = packed he B hb) : A = B := by
  subst E
  have f (U : Finset (Fin n)) (hu : U ⊆ D) (x : ↥D) :
      indexSet hd x ∈ packed hd U hu ↔ x.val ∈ U := by
    constructor
    · intro e
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp e
      have hx := congrArg Subtype.val ((indexSet hd).injective hi)
      exact hx ▸ i.property
    · intro hx
      exact Finset.mem_image.mpr ⟨⟨x.val, hx⟩, Finset.mem_attach _ _, rfl⟩
  ext x
  by_cases hx : x ∈ D
  · exact (f A ha ⟨x, hx⟩).symm.trans (by rw [h]; exact f B hb ⟨x, hx⟩)
  · exact iff_of_false (fun hA => hx (ha hA)) (fun hB => hx (hb hB))

private abbrev Lev (m n : ℕ) := Fin (m * (n + 1))

private def firsts (s : Stack m n) : Finset (Lev m n) :=
  Finset.univ.image (starts s)

private theorem mem_firsts (s : Stack m n) (x : Lev m n) :
    x ∈ firsts s ↔ ∃ i, starts s i = x := by
  simp [firsts]

private theorem card_firsts (s : Stack m n) : (firsts s).card = m := by
  unfold firsts
  rw [Finset.card_image_of_injective _ (starts s).injective]
  simp

/-- Use the increasing enumeration of a set to express its levels as ranks
in the level type for a strip of stamps. -/
private noncomputable def ranks {N : ℕ} (T : Finset (Fin N)) (h : T.card = m) :
    ↥T ≃o Fin (1 * m) :=
  (T.orderIsoOfFin (h.trans (one_mul m).symm)).symm

private def member (s : Stack m n) (i : Fin m) : ↥(firsts s) :=
  ⟨s (i, 0), Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩

/-- Compress the first column in order and turn it into a horizontal strip. -/
private noncomputable def strip (s : Stack m n) : Fin 1 × Fin m ≃ Fin (1 * m) :=
  Equiv.ofBijective (fun a => ranks _ (card_firsts s) (member s a.2)) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp⟩
    intro a b eq
    have e := (ranks _ (card_firsts s)).injective eq
    exact Prod.ext (Subsingleton.elim _ _)
      (congrArg Prod.fst (s.injective (congrArg Subtype.val e))))

private theorem strip_lt (s : Stack m n) (a b : Fin 1 × Fin m) :
    (strip s a).val < (strip s b).val ↔ (s (a.2, 0)).val < (s (b.2, 0)).val :=
  (ranks _ (card_firsts s)).lt_iff_lt (x := member s a.2) (y := member s b.2)

/-- The first column inherits the noncrossing condition for vertical creases.
Compressing away the other levels preserves all comparisons. -/
private theorem strip_folds (s : Stack m n) (hs : IsFolding s) : IsFolding (strip s) := by
  constructor
  · intro a b c d hab
    omega
  · intro a b c d hab _ hcd _ hp
    have h := hs.1 (a.2, 0) (b.2, 0) (c.2, 0) (d.2, 0) hab rfl hcd rfl hp
    simpa only [Cross, min_lt_iff, lt_min_iff, max_lt_iff, lt_max_iff, strip_lt] using h

/-- Encode ordered starts as a set of levels and a legal stamp folding. -/
private noncomputable def firstCode (s : Stack m n) (hs : IsFolding s) :
    {t : Finset (Fin (m * (n + 1))) // t.card = m} ×
    {ℓ : Fin 1 × Fin m ≃ Fin (1 * m) // IsFolding ℓ} :=
  (⟨firsts s, card_firsts s⟩, ⟨strip s, strip_folds s hs⟩)

private theorem ranks_inj {N : ℕ} {A B : Finset (Fin N)} {ha : A.card = m}
    {hb : B.card = m} {x : ↥A} {y : ↥B} (h : A = B) (e : ranks A ha x = ranks B hb y) :
    x.val = y.val := by
  subst B
  exact congrArg Subtype.val ((ranks A ha).injective e)

private theorem firstCode_inj {s t : Stack m n} (hs : IsFolding s) (ht : IsFolding t)
    (e : firstCode s hs = firstCode t ht) : ∀ i : Fin m, s (i, 0) = t (i, 0) := by
  have h := Prod.mk.inj e
  have same : firsts s = firsts t := congrArg Subtype.val h.1
  have perm : strip s = strip t := congrArg Subtype.val h.2
  intro i
  exact ranks_inj (ha := card_firsts s) (hb := card_firsts t)
    (x := member s i) (y := member t i) same (DFunLike.congr_fun perm (0, i))

private theorem ends_outside (s : Stack m n) (hn : 0 < n) :
    (ends s).val ⊆ Finset.univ \ firsts s := by
  intro x hx
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
  obtain ⟨i, hi⟩ : ∃ i, s (i, Fin.last n) = x := by simpa [ends] using hx
  rintro h
  obtain ⟨j, hj⟩ := (mem_firsts s x).mp h
  have e : 0 = n := congrArg (fun a : Fin m × Fin (n + 1) => a.2.val)
    (s.injective (hj.trans hi.symm))
  omega

private theorem card_outside (s : Stack m n) :
    (Finset.univ \ firsts s).card = m * (n + 1) - m := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), card_firsts,
    Finset.card_univ, Fintype.card_fin]

/-- The levels incident with creases of parity p. -/
private def active (s : Stack m n) (p : Fin 2) : Finset (Lev m n) :=
  Finset.univ \ ((if 0 ≠ p.val then firsts s else ∅) ∪
    (if n % 2 = p.val then (ends s).val else ∅))

/-- Matched slots in a map of width n+1, with a missing left edge for odd
parity and a missing right edge for parity n mod 2. -/
def slots (m n : ℕ) (p : Fin 2) : ℕ :=
  m * (n + 1) - ((if 0 ≠ p.val then m else 0) + (if n % 2 = p.val then m else 0))

private theorem card_active (s : Stack m n) (hn : 0 < n) (p : Fin 2) :
    (active s p).card = slots m n p := by
  have disj : Disjoint (firsts s) (ends s).val :=
    Finset.disjoint_left.mpr fun _ ha hb => (Finset.mem_sdiff.mp (ends_outside s hn hb)).2 ha
  unfold active slots
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  split_ifs <;> simp [Finset.card_union_of_disjoint disj, card_firsts, (ends s).property]

private theorem mem_active (s : Stack m n) (p : Fin 2) (x : Lev m n) :
    x ∈ active s p ↔ mate s p x ≠ x := by
  rw [Ne, fixed_levels, ← mem_firsts]
  unfold active
  split_ifs <;> simp_all

private abbrev Choice (n k : ℕ) := {t : Finset (Fin n) // t.card = k}

/-- Index the last-column set inside the complement of the ordered starts. -/
private noncomputable def endCode (s : Stack m n) (hn : 0 < n) :
    Choice (m * (n + 1) - m) m :=
  ⟨packed (card_outside s) (ends s).val (ends_outside s hn),
    (card_packed _ _ _).trans (ends s).property⟩

/-- Record only the matched levels, in increasing order. Each arc supplies
one up-step and one down-step, even when one parity has no arcs. -/
private noncomputable def openCode (s : Stack m n) (hn : 0 < n) (p : Fin 2) :
    {w : DyckWord // w.semilength = slots m n p / 2} := by
  let w := matchingWord (active s p) (mate s p) (mate_twice s p) (mem_active s p)
  refine ⟨w, ?_⟩
  have h := DyckWord.two_mul_semilength_eq_length (p := w)
  change 2 * w.semilength =
    (((active s p).sort (· ≤ ·)).map fun i => if i < mate s p i then DyckStep.U else DyckStep.D).length at h
  rw [List.length_map, Finset.length_sort, card_active s hn p] at h
  omega

/-- Once the endpoints agree, both words are read on exactly the same
sorted domain. Off that domain the mate is the level itself. -/
private theorem same_openings {s t : Stack m n} (hn : 0 < n) (p : Fin 2)
    (dom : active s p = active t p) (code : openCode s hn p = openCode t hn p)
    (x : Lev m n) : x < mate s p x ↔ x < mate t p x := by
  by_cases hx : x ∈ active s p
  · have eq := congrArg (fun w => w.val.toList) code
    change ((active s p).sort (· ≤ ·)).map (fun i => if i < mate s p i then DyckStep.U else DyckStep.D) =
      ((active t p).sort (· ≤ ·)).map (fun i => if i < mate t p i then DyckStep.U else DyckStep.D) at eq
    rw [← dom] at eq
    have e := List.map_inj_left.mp eq x ((Finset.mem_sort _).mpr hx)
    split_ifs at e <;> simp_all only [iff_self]
  · have ht : x ∉ active t p := dom ▸ hx
    rw [mem_active, not_ne_iff] at hx ht
    rw [hx, ht]

private noncomputable def encode (s : Stack m n) (hs : IsFolding s) (hn : 0 < n) :=
  (firstCode s hs, endCode s hn, openCode s hn 0, openCode s hn 1)

/-- Equality of the first coordinate fixes the domain for decoding the ends.
Together these fix the domains for decoding both opening sets. -/
private theorem recover {s t : Stack m n} (hn : 0 < n)
    (hs : IsFolding s) (ht : IsFolding t) (e : encode s hs hn = encode t ht hn) : s = t := by
  have ⟨headEq, rest⟩ := Prod.mk.inj e
  have hstart : starts s = starts t := Function.Embedding.ext (firstCode_inj hs ht headEq)
  have ⟨eend, bits⟩ := Prod.mk.inj rest
  have hfirst : firsts s = firsts t := by unfold firsts; rw [hstart]
  have hend : (ends s).val = (ends t).val :=
    packed_inj (ha := ends_outside s hn) (hb := ends_outside t hn)
      (by rw [hfirst]) (congrArg Subtype.val eend)
  have domains (p : Fin 2) : active s p = active t p := by
    unfold active
    rw [hfirst, hend]
  have mates (p : Fin 2) : mate s p = mate t p := by
    have code : openCode s hn p = openCode t hn p := by
      rcases Prod.mk.inj bits with ⟨h0,h1⟩
      by_cases ep : p = 0
      · exact ep.symm ▸ h0
      · have ep' : p = 1 := by omega
        exact ep'.symm ▸ h1
    apply unique_matching (mate_twice s p) (mate_twice t p) (nested_mate hs p) (nested_mate ht p)
    · exact same_openings hn p (domains p) code
    · intro x
      rw [fixed_levels, fixed_levels, hstart, hend]
  ext ⟨i, j⟩ : 1
  induction j using Fin.induction with
  | zero => exact DFunLike.congr_fun hstart i
  | succ j ih =>
    let p : Fin 2 := ⟨j.val % 2, by omega⟩
    have hj : step p j.castSucc = j.succ := by
      simp [step, p, j.isLt, Fin.ext_iff]
    have follow (u : Stack m n) : mate u p (u (i, j.castSucc)) = u (i, j.succ) := by
      rw [mate_cell]
      exact congrArg (fun c => u (i, c)) hj
    rw [← follow, ← follow t, mates, ih]

/-- Combine any stamp upper bound for the first column with the disjoint
end sets and the two Dyck words. The width is n + 1. At width two the
empty word contributes a factor of one. -/
theorem upper (m n : ℕ) (hn : 0 < n) {S : ℕ} (hS : StampUpperBound m S) :
    UpperBound m (n + 1)
      (((m * (n + 1)).choose m * S) * ((m * (n + 1) - m).choose m *
        (catalan (slots m n 0 / 2) * catalan (slots m n 1 / 2)))) := by
  let f := fun s : {s : Stack m n // IsFolding s} => encode s.val s.property hn
  have inj : Function.Injective f :=
    fun s t e => Subtype.ext (recover hn s.property t.property e)
  have h := Nat.card_le_card_of_injective f inj
  unfold UpperBound count
  unfold StampUpperBound UpperBound count at hS
  refine h.trans ?_
  simp only [Choice, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_prod,
    Fintype.card_fin,
    Fintype.card_finset_len, DyckWord.card_dyckWord_semilength_eq_catalan]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hS)

theorem upper_3_16 : UpperBound 3 16
    46473402793543638399957692851200 := by
  have h := upper 3 15 (by decide) StampFoldingSmall.upper_three
  simp only [catalan_eq_centralBinom_div, Nat.centralBinom,
    Nat.choose_eq_descFactorial_div_factorial] at h
  exact h

theorem upper_3_17 : UpperBound 3 17
    3595810657648274677859177139955200 := by
  have h := upper 3 16 (by decide) StampFoldingSmall.upper_three
  simp only [catalan_eq_centralBinom_div, Nat.centralBinom,
    Nat.choose_eq_descFactorial_div_factorial] at h
  exact h

theorem upper_3_18 : UpperBound 3 18
    277977618950681411850755088286300800 := by
  have h := upper 3 17 (by decide) StampFoldingSmall.upper_three
  simp only [catalan_eq_centralBinom_div, Nat.centralBinom,
    Nat.choose_eq_descFactorial_div_factorial] at h
  exact h

theorem upper_4_13 : UpperBound 4 13
    1402366156482827124365079084582528000 := by
  have h := upper 4 12 (by decide) StampFoldingCount.upper_four
  simp only [catalan_eq_centralBinom_div, Nat.centralBinom,
    Nat.choose_eq_descFactorial_div_factorial] at h
  exact h

theorem upper_4_14 : UpperBound 4 14
    541257570692476220316297838571256960000 := by
  have h := upper 4 13 (by decide) StampFoldingCount.upper_four
  simp only [catalan_eq_centralBinom_div, Nat.centralBinom,
    Nat.choose_eq_descFactorial_div_factorial] at h
  exact h

theorem upper_4_15 : UpperBound 4 15
    199343531430303176361890244188996893440000 := by
  have h := upper 4 14 (by decide) StampFoldingCount.upper_four
  simp only [catalan_eq_centralBinom_div, Nat.centralBinom,
    Nat.choose_eq_descFactorial_div_factorial] at h
  exact h

theorem upper_4_16 : UpperBound 4 16
    72609628937571617173823570477818046287564800 := by
  have h := upper 4 15 (by decide) StampFoldingCount.upper_four
  simp only [catalan_eq_centralBinom_div, Nat.centralBinom,
    Nat.choose_eq_descFactorial_div_factorial] at h
  exact h

theorem upper_4_17 : UpperBound 4 17
    25532861024180867266709009713224534118979312640 := by
  have h := upper 4 16 (by decide) StampFoldingCount.upper_four
  simp only [catalan_eq_centralBinom_div, Nat.centralBinom,
    Nat.choose_eq_descFactorial_div_factorial] at h
  exact h

theorem upper_4_18 : UpperBound 4 18
    8903480350103377628590105994918432154089200262400 := by
  have h := upper 4 17 (by decide) StampFoldingCount.upper_four
  simp only [catalan_eq_centralBinom_div, Nat.centralBinom,
    Nat.choose_eq_descFactorial_div_factorial] at h
  exact h

theorem upper_5_11 : UpperBound 5 11
    8711575320798821896265340959707920672000 := by
  have h := upper 5 10 (by decide) StampFoldingCount.upper_five
  simp only [catalan_eq_centralBinom_div, Nat.centralBinom,
    Nat.choose_eq_descFactorial_div_factorial] at h
  exact h

theorem upper_5_12 : UpperBound 5 12
    17620193025008357975517878828165357961292800 := by
  have h := upper 5 11 (by decide) StampFoldingCount.upper_five
  simp only [catalan_eq_centralBinom_div, Nat.centralBinom,
    Nat.choose_eq_descFactorial_div_factorial] at h
  exact h

theorem upper_5_13 : UpperBound 5 13
    32827897331442391532707039854202478474276044800 := by
  have h := upper 5 12 (by decide) StampFoldingCount.upper_five
  simp only [catalan_eq_centralBinom_div, Nat.centralBinom,
    Nat.choose_eq_descFactorial_div_factorial] at h
  exact h

theorem upper_5_14 : UpperBound 5 14
    59424829241422636006041852721225078880192257996800 := by
  have h := upper 5 13 (by decide) StampFoldingCount.upper_five
  simp only [catalan_eq_centralBinom_div, Nat.centralBinom,
    Nat.choose_eq_descFactorial_div_factorial] at h
  exact h

theorem upper_5_15 : UpperBound 5 15
    101429307119784989817982817534369875783845005223012000 := by
  have h := upper 5 14 (by decide) StampFoldingCount.upper_five
  simp only [catalan_eq_centralBinom_div, Nat.centralBinom,
    Nat.choose_eq_descFactorial_div_factorial] at h
  exact h

theorem upper_5_16 : UpperBound 5 16
    169520087059316736166833001296718861562283173996470080000 := by
  have h := upper 5 15 (by decide) StampFoldingCount.upper_five
  simp only [catalan_eq_centralBinom_div, Nat.centralBinom,
    Nat.choose_eq_descFactorial_div_factorial] at h
  exact h

theorem upper_5_17 : UpperBound 5 17
    271085410518618024642237791828633816566622051279644856640000 := by
  have h := upper 5 16 (by decide) StampFoldingCount.upper_five
  simp only [catalan_eq_centralBinom_div, Nat.centralBinom,
    Nat.choose_eq_descFactorial_div_factorial] at h
  exact h

theorem upper_5_18 : UpperBound 5 18
    426602646481072619376692704070687319961954324287915591009120000 := by
  have h := upper 5 17 (by decide) StampFoldingCount.upper_five
  simp only [catalan_eq_centralBinom_div, Nat.centralBinom,
    Nat.choose_eq_descFactorial_div_factorial] at h
  exact h

theorem upper_6_9 : UpperBound 6 9
    75936781102034865270329641954222691973120 := by
  have h := upper 6 8 (by decide) StampFoldingCount.upper_six
  simp only [catalan_eq_centralBinom_div, Nat.centralBinom,
    Nat.choose_eq_descFactorial_div_factorial] at h
  exact h

theorem upper_6_10 : UpperBound 6 10
    916250037300434614726929699064598613987225600 := by
  have h := upper 6 9 (by decide) StampFoldingCount.upper_six
  simp only [catalan_eq_centralBinom_div, Nat.centralBinom,
    Nat.choose_eq_descFactorial_div_factorial] at h
  exact h

theorem upper_6_11 : UpperBound 6 11
    9533221385050870501098124373660399748929763409920 := by
  have h := upper 6 10 (by decide) StampFoldingCount.upper_six
  simp only [catalan_eq_centralBinom_div, Nat.centralBinom,
    Nat.choose_eq_descFactorial_div_factorial] at h
  exact h

theorem upper_6_12 : UpperBound 6 12
    93268586477114934415848227151887934398804499132776448 := by
  have h := upper 6 11 (by decide) StampFoldingCount.upper_six
  simp only [catalan_eq_centralBinom_div, Nat.centralBinom,
    Nat.choose_eq_descFactorial_div_factorial] at h
  exact h

theorem upper_6_13 : UpperBound 6 13
    826573867947248549417951501217773227547844963602693084160 := by
  have h := upper 6 12 (by decide) StampFoldingCount.upper_six
  simp only [catalan_eq_centralBinom_div, Nat.centralBinom,
    Nat.choose_eq_descFactorial_div_factorial] at h
  exact h

theorem upper_6_14 : UpperBound 6 14
    7020507945573160749436391438922803456791749276609332432793600 := by
  have h := upper 6 13 (by decide) StampFoldingCount.upper_six
  simp only [catalan_eq_centralBinom_div, Nat.centralBinom,
    Nat.choose_eq_descFactorial_div_factorial] at h
  exact h

theorem upper_6_15 : UpperBound 6 15
    55557259785843413048631320174433540008806701340616254776096768000 := by
  have h := upper 6 14 (by decide) StampFoldingCount.upper_six
  simp only [catalan_eq_centralBinom_div, Nat.centralBinom,
    Nat.choose_eq_descFactorial_div_factorial] at h
  exact h

theorem upper_6_16 : UpperBound 6 16
    426187057804602321963458477018685631078203328854018364042606049280000 := by
  have h := upper 6 15 (by decide) StampFoldingCount.upper_six
  simp only [catalan_eq_centralBinom_div, Nat.centralBinom,
    Nat.choose_eq_descFactorial_div_factorial] at h
  exact h

theorem upper_6_17 : UpperBound 6 17
    3100279847611052876741654139769989987266940811826192545782982565414400000 := by
  have h := upper 6 16 (by decide) StampFoldingCount.upper_six
  simp only [catalan_eq_centralBinom_div, Nat.centralBinom,
    Nat.choose_eq_descFactorial_div_factorial] at h
  exact h

theorem upper_6_18 : UpperBound 6 18
    22023281694363620973513548997351294189959906689433293709188852426596054528000 := by
  have h := upper 6 17 (by decide) StampFoldingCount.upper_six
  simp only [catalan_eq_centralBinom_div, Nat.centralBinom,
    Nat.choose_eq_descFactorial_div_factorial] at h
  exact h

theorem upper_7_8 : UpperBound 7 8
    59392038587065217804958700027041577290240000 := by
  have h := upper 7 7 (by decide) StampFoldingCount.upper_seven
  simp only [catalan_eq_centralBinom_div, Nat.centralBinom,
    Nat.choose_eq_descFactorial_div_factorial] at h
  exact h

theorem upper_7_9 : UpperBound 7 9
    4123738800896686821460408735043760096352990080000 := by
  have h := upper 7 8 (by decide) StampFoldingCount.upper_seven
  simp only [catalan_eq_centralBinom_div, Nat.centralBinom,
    Nat.choose_eq_descFactorial_div_factorial] at h
  exact h

theorem upper_7_10 : UpperBound 7 10
    251850915586469334627320520668654916448380531141580800 := by
  have h := upper 7 9 (by decide) StampFoldingCount.upper_seven
  simp only [catalan_eq_centralBinom_div, Nat.centralBinom,
    Nat.choose_eq_descFactorial_div_factorial] at h
  exact h

theorem upper_7_11 : UpperBound 7 11
    12934048861393126360277557195305439904220909530027347814400 := by
  have h := upper 7 10 (by decide) StampFoldingCount.upper_seven
  simp only [catalan_eq_centralBinom_div, Nat.centralBinom,
    Nat.choose_eq_descFactorial_div_factorial] at h
  exact h

theorem upper_7_12 : UpperBound 7 12
    612288585824630662504416710494624501481623276195713921460070400 := by
  have h := upper 7 11 (by decide) StampFoldingCount.upper_seven
  simp only [catalan_eq_centralBinom_div, Nat.centralBinom,
    Nat.choose_eq_descFactorial_div_factorial] at h
  exact h

theorem upper_7_13 : UpperBound 7 13
    25820236485470726214351406051067987719092914448051404407190972928000 := by
  have h := upper 7 12 (by decide) StampFoldingCount.upper_seven
  simp only [catalan_eq_centralBinom_div, Nat.centralBinom,
    Nat.choose_eq_descFactorial_div_factorial] at h
  exact h

theorem upper_7_14 : UpperBound 7 14
    1029231800233432500154239741302328696389135881104781088734399281536716800 := by
  have h := upper 7 13 (by decide) StampFoldingCount.upper_seven
  simp only [catalan_eq_centralBinom_div, Nat.centralBinom,
    Nat.choose_eq_descFactorial_div_factorial] at h
  exact h

theorem upper_7_15 : UpperBound 7 15
    37771673127580943147494970933304665086046324605222294327414022847309684019200 := by
  have h := upper 7 14 (by decide) StampFoldingCount.upper_seven
  simp only [catalan_eq_centralBinom_div, Nat.centralBinom,
    Nat.choose_eq_descFactorial_div_factorial] at h
  exact h

theorem upper_7_16 : UpperBound 7 16
    1330166857650400684765143672698521628849181385207140515295832840438868990871859200 := by
  have h := upper 7 15 (by decide) StampFoldingCount.upper_seven
  simp only [catalan_eq_centralBinom_div, Nat.centralBinom,
    Nat.choose_eq_descFactorial_div_factorial] at h
  exact h

theorem upper_7_17 : UpperBound 7 17
    44025172803595128142662074198315157897187718781754903703261266751266418915741444978688 := by
  have h := upper 7 16 (by decide) StampFoldingCount.upper_seven
  simp only [catalan_eq_centralBinom_div, Nat.centralBinom,
    Nat.choose_eq_descFactorial_div_factorial] at h
  exact h

theorem upper_7_18 : UpperBound 7 18
    1411911761245736924175817749132124302133903978340416789978800777525217054193164345086000000 := by
  have h := upper 7 17 (by decide) StampFoldingCount.upper_seven
  simp only [catalan_eq_centralBinom_div, Nat.centralBinom,
    Nat.choose_eq_descFactorial_div_factorial] at h
  exact h

end LeapsInBounds.Proofs.MapFoldingCatalan
