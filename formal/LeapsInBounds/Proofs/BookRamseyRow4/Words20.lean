module

@[expose] public section

/-!
# The five words at `(4, 20)@47`

At a root of maximum degree `k = 17`, a local vertex is *exceptional* if it is not good (local degree `q < 3`, or
loss `a ≥ 1`). Each exceptional vertex is recorded by `(q, a)`; the graph on them is the local graph restricted to
the exceptions, without edges between two cubic exceptions (an edge between two vertices `L` changes none of the
rules below, since both have `r = 0`, as a good neighbour has). The rules are:

* the costs `(3 - q)(7 - q) + 2(9 - q)a` sum to at most 77 (the rooted row at `t = 7`);
* `Σ (3 - q)` is odd (the handshake in `H`, 17 vertices);
* a vertex of local degree `q ≤ 2` has all its `q` neighbours exceptional (a good vertex has only cubic neighbours);
* at `B` (`q = 2`) the loss is at least `1 + r_y + r_z` for its two neighbours, at `L` (`q = 3`, `a ≥ 1`) at least
  the sum of the two largest neighbouring `r` (good neighbours have `r = 0`) (the two-page bound);
* two `F` (`q = 1`) of loss 0 are not adjacent (the triangle identity);
* at every `L`: `2 Σ_{x ∼ L} r_x + 2 #F + #B ≥ 5 + #I` (the walk rule at `L`, from the depth-three tree).

`words20_ok` checks, by one kernel evaluation over every sorted list of at most six exceptional vertices and every
graph on them, that the configurations obeying these rules are exactly the words `I`, `III`, `IFF`, `IFL`, `FBL`.
Six is the most: every exceptional vertex costs at least 12, and `7 · 12 > 77`.

-/

namespace LeapsInBounds.Proofs.BookRamseyRow4.Words20

/-- The cost of an exceptional vertex of local degree `q` and loss `a` (the rooted row at `t = 7`, cell `(4, 20)@47`). -/
def cost (q a : Nat) : Nat := (3 - q) * (7 - q) + 2 * (9 - q) * a

/-- `r = 3 - q`. -/
def rr (q : Nat) : Nat := 3 - q

/-- The exceptional vertex types `(q, a)` within the budget, sorted by `q`, then `a` (`B` has loss at least 1 by the
loss rule at `B`). -/
def vtypes : List (Nat × Nat) :=
  ((List.range 4).flatMap fun q => (List.range 7).map fun a => (q, a)).filter
    fun p => (decide (p.1 < 3) || decide (1 ≤ p.2)) && (p.1 != 2 || decide (1 ≤ p.2)) && decide (cost p.1 p.2 ≤ 77)

/-- The suffixes of a list, longest first. -/
def suffixes {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (x :: xs) :: suffixes xs

/-- Every nondecreasing list (in the order of `ts`) of at most `fuel` types whose costs fit in `budget`
satisfies `P`. -/
def allV (P : List (Nat × Nat) → Bool) : Nat → Nat → List (Nat × Nat) → List (Nat × Nat) → Bool
  | 0, _, _, acc => P acc.reverse
  | fuel + 1, budget, ts, acc =>
      P acc.reverse && (suffixes ts).all fun s =>
        match s with
        | [] => true
        | t :: _ => if cost t.1 t.2 ≤ budget then allV P fuel (budget - cost t.1 t.2) s (t :: acc) else true

/-- The sublists of `l` of length `k`, in order. -/
def chooseL : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, x :: xs => (chooseL k xs).map (x :: ·) ++ chooseL (k + 1) xs

/-- The neighbour choices of vertex `i`: none for a cubic vertex (`L`), else `q_i` of the other vertices. -/
def opts (vs : List (Nat × Nat)) (i : Nat) : List (List Nat) :=
  if (vs.getD i (0, 0)).1 = 3 then [[]]
  else chooseL (vs.getD i (0, 0)).1 ((List.range vs.length).filter fun j => j != i)

/-- The choice `c` of vertex `i` agrees with the choices `T` of the earlier vertices: for two non-cubic vertices,
each lists the other or neither does. -/
def consistent (vs : List (Nat × Nat)) (T : List (List Nat)) (i : Nat) (c : List Nat) : Bool :=
  (vs.getD i (0, 0)).1 == 3 || (List.range i).all fun j =>
    (vs.getD j (0, 0)).1 == 3 || (c.contains j == (T.getD j []).contains i)

/-- Every consistent extension of the choices `T` by `k` more choices satisfies `P`. -/
def allT (vs : List (Nat × Nat)) (P : List (List Nat) → Bool) : Nat → List (List Nat) → Bool
  | 0, T => P T
  | k + 1, T => (opts vs T.length).all fun c => !consistent vs T T.length c || allT vs P k (T ++ [c])

/-- Adjacency of the exceptional vertices `i, j` under the choices `T`. -/
def adj (T : List (List Nat)) (i j : Nat) : Bool := (T.getD i []).contains j || (T.getD j []).contains i

/-- The neighbours of `i` among the `e` exceptional vertices, in increasing order. -/
def nbrsT (e : Nat) (T : List (List Nat)) (i : Nat) : List Nat := (List.range e).filter fun j => adj T i j

/-- The sum of the two largest entries of a list of at most three naturals (padded with zeros). -/
def top2 (l : List Nat) : Nat := if l.length = 3 then l.sum - l.foldl min (l.headD 0) else l.sum

/-- The rules of the word search. -/
def adm (vs : List (Nat × Nat)) (T : List (List Nat)) : Bool :=
  let q := fun i => (vs.getD i (0, 0)).1
  let a := fun i => (vs.getD i (0, 0)).2
  let nI := (vs.filter fun p => p.1 == 0).length
  let nF := (vs.filter fun p => p.1 == 1).length
  let nB := (vs.filter fun p => p.1 == 2).length
  (vs.map fun p => rr p.1).sum % 2 == 1 &&
  (List.range vs.length).all fun i =>
    let nb := nbrsT vs.length T i
    (decide (3 ≤ q i) || nb.length == q i) && (decide (q i < 3) || decide (nb.length ≤ 3)) &&
    (q i != 2 || match nb with
      | [j, l] => decide (1 + rr (q j) + rr (q l) ≤ a i)
      | _ => false) &&
    (q i != 3 || (decide (1 ≤ a i) && decide (top2 (nb.map fun j => rr (q j)) ≤ a i) &&
      decide (5 + nI ≤ 2 * (nb.map fun j => rr (q j)).sum + 2 * nF + nB))) &&
    (q i != 1 || a i != 0 || match nb with
      | [j] => !(q j == 1 && a j == 0)
      | _ => true)

/-- The five words: the sorted local-degree list, and the exceptional neighbours of the vertices with edges. -/
def isWord (vs : List (Nat × Nat)) (T : List (List Nat)) : Bool :=
  let qs := vs.map Prod.fst
  let nb := nbrsT vs.length T
  qs == [0] || qs == [0, 0, 0] ||
  (qs == [0, 1, 1] && nb 1 == [2] && nb 2 == [1]) ||
  (qs == [0, 1, 3] && nb 1 == [2] && nb 2 == [1]) ||
  (qs == [1, 2, 3] && nb 0 == [1] && nb 1 == [0, 2] && nb 2 == [1])

/-- The check: every admissible configuration of at most six exceptional vertices is one of the five words. -/
def words20 : Bool :=
  allV (fun vs => allT vs (fun T => !adm vs T || isWord vs T) vs.length []) 6 77 vtypes []

theorem words20_ok : words20 = true := by decide +kernel

/-! ## Soundness of the search -/

/-- `l` takes its entries from `ts` in order, with repetition (a sorted multiset of entries of `ts`). -/
inductive Pick {α : Type} : List α → List α → Prop
  | nil (ts : List α) : Pick ts []
  | here {t : α} {rest l : List α} : Pick (t :: rest) l → Pick (t :: rest) (t :: l)
  | skip {t : α} {rest l : List α} : Pick rest l → Pick (t :: rest) l

theorem mem_suffixes_self {α : Type} (l : List α) : l ∈ suffixes l := by
  cases l <;> simp [suffixes]

theorem mem_suffixes_cons {α : Type} {s : List α} (x : α) {xs : List α} (h : s ∈ suffixes xs) :
    s ∈ suffixes (x :: xs) := by
  simp [suffixes, h]

theorem pick_cons {α : Type} {ts : List α} {t : α} {l : List α} (h : Pick ts (t :: l)) :
    ∃ rest, t :: rest ∈ suffixes ts ∧ Pick (t :: rest) l := by
  generalize hl : t :: l = l0 at h
  induction h with
  | nil => cases hl
  | @here t0 rest l0' hp _ =>
      injection hl with e1 e2; subst e1; subst e2
      exact ⟨rest, mem_suffixes_self _, hp⟩
  | @skip t0 rest l0' _ ih =>
      obtain ⟨r, hr, hp⟩ := ih hl
      exact ⟨r, mem_suffixes_cons t0 hr, hp⟩

/-- Every list picked from `ts` within the length and cost bounds reaches `P`. -/
theorem allV_sound (P : List (Nat × Nat) → Bool) :
    ∀ (fuel budget : Nat) (ts acc l : List (Nat × Nat)), allV P fuel budget ts acc = true → Pick ts l →
      l.length ≤ fuel → (l.map fun p => cost p.1 p.2).sum ≤ budget → P (acc.reverse ++ l) = true := by
  intro fuel
  induction fuel with
  | zero =>
      intro budget ts acc l h _ hlen _
      have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this; simpa [allV] using h
  | succ fuel ih =>
      intro budget ts acc l h hp hlen hcost
      simp only [allV, Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨h0, hs⟩ := h
      cases l with
      | nil => simpa using h0
      | cons t l' =>
          obtain ⟨rest, hmem, hp'⟩ := pick_cons hp
          have hst := hs _ hmem
          simp only [List.map_cons, List.sum_cons] at hcost
          have hc : cost t.1 t.2 ≤ budget := by omega
          simp only [hc, ite_true] at hst
          have := ih (budget - cost t.1 t.2) (t :: rest) (t :: acc) l' hst hp'
            (by simp at hlen; omega) (by omega)
          simpa using this

/-- Every sublist of `l` of length `k` is among `chooseL k l`. -/
theorem mem_chooseL {l l' : List Nat} (hs : l'.Sublist l) : ∀ k, l'.length = k → l' ∈ chooseL k l := by
  induction hs with
  | slnil => intro k hk; simp only [List.length_nil] at hk; subst hk; simp [chooseL]
  | cons x _ ih =>
      intro k hk
      cases k with
      | zero => rw [List.eq_nil_of_length_eq_zero hk]; simp [chooseL]
      | succ k => simp only [chooseL, List.mem_append]; exact Or.inr (ih (k + 1) hk)
  | cons_cons x _ ih =>
      intro k hk
      cases k with
      | zero => simp at hk
      | succ k =>
          simp only [chooseL, List.mem_append, List.mem_map]
          exact Or.inl ⟨_, ih k (by simpa using hk), rfl⟩

/-- Every extension of `T0` by `k` choices from `opts`, each consistent with the choices before it, reaches `P`. -/
theorem allT_sound (vs : List (Nat × Nat)) (P : List (List Nat) → Bool) :
    ∀ (k : Nat) (T0 Text : List (List Nat)), allT vs P k T0 = true → Text.length = k →
      (∀ m, m < k → Text.getD m [] ∈ opts vs (T0.length + m) ∧
        consistent vs (T0 ++ Text.take m) (T0.length + m) (Text.getD m []) = true) →
      P (T0 ++ Text) = true := by
  intro k
  induction k with
  | zero =>
      intro T0 Text h hl _
      have : Text = [] := List.eq_nil_of_length_eq_zero hl
      subst this; simpa [allT] using h
  | succ k ih =>
      intro T0 Text h hl hc
      cases Text with
      | nil => simp at hl
      | cons c rest =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
          obtain ⟨hm, hcons⟩ := hc 0 (by omega)
          simp only [List.getD_cons_zero, Nat.add_zero, List.take_zero, List.append_nil] at hm hcons
          simp only [allT, List.all_eq_true] at h
          have h1 := h c hm
          rw [hcons] at h1
          simp only [Bool.not_true, Bool.false_or] at h1
          have := ih (T0 ++ [c]) rest h1 hl (by
            intro m hmk
            obtain ⟨a1, a2⟩ := hc (m + 1) (by omega)
            simp only [List.getD_cons_succ, List.take_succ_cons] at a1 a2
            simp only [List.length_append, List.length_singleton, List.append_assoc, List.singleton_append]
            refine ⟨by rw [show T0.length + 1 + m = T0.length + (m + 1) by omega]; exact a1, ?_⟩
            rw [show T0.length + 1 + m = T0.length + (m + 1) by omega]; exact a2)
          simpa using this

/-- **Soundness**: an admissible configuration whose types are picked from `vtypes` (at most six, within the
budget), with a neighbour choice `T` from `opts` consistent at every vertex, is one of the five words. -/
theorem words_sound (vs : List (Nat × Nat)) (hp : Pick vtypes vs) (hlen : vs.length ≤ 6)
    (hcost : (vs.map fun p => cost p.1 p.2).sum ≤ 77) (T : List (List Nat)) (hT : T.length = vs.length)
    (hc : ∀ m, m < vs.length → T.getD m [] ∈ opts vs m ∧ consistent vs (T.take m) m (T.getD m []) = true)
    (hadm : adm vs T = true) : isWord vs T = true := by
  have h1 := allV_sound _ 6 77 vtypes [] vs words20_ok hp hlen hcost
  simp only [List.reverse_nil, List.nil_append] at h1
  have h2 := allT_sound vs _ vs.length [] T h1 hT (by simpa using hc)
  simpa [hadm] using h2

end LeapsInBounds.Proofs.BookRamseyRow4.Words20
