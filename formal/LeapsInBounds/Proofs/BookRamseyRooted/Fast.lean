module

public import LeapsInBounds.Proofs.BookRamseyRooted.Graph

@[expose] public section

/-! A version of `value` that the kernel can run: lists instead of finite sets,
and one look-up per embedding instead of one pass per type. -/

open Finset

namespace LeapsInBounds.Proofs.BookRamseyRooted

def bitL (H k : ℕ) : Bool := H.testBit k

/-- The bits of vertex `a` over the listed vertices. -/
def extL (H : ℕ) (φ : List ℕ) (a : ℕ) : ℕ :=
  fromBits (φ.map (fun p => bitL H (pos a p)) ++ [bitL H (pos a a)])

def codeL (H : ℕ) : List ℕ → List ℕ → ℕ → ℕ
  | [], _, _ => 0
  | a :: rest, prev, u => extL H prev a * 2 ^ tri u + codeL H rest (prev ++ [a]) (u + 1)

def restL (φ : List ℕ) : List ℕ := [0, 1, 2, 3, 4].filter fun a => !φ.contains a

def phisL : ℕ → List (List ℕ)
  | 0 => [[]]
  | t + 1 => (phisL t).flatMap fun φ => (restL φ).map fun a => φ ++ [a]

def termL (M t : ℕ) (P : Poly) (H : ℕ) (φ : List ℕ) : ℤ :=
  let es := (restL φ).map fun a => (a, extL H φ a)
  alpha0 M t * P.q0
    + alpha1 M t * (es.map fun x => P.q1 x.2).sum
    + alpha2 M t * (es.map fun x => (es.map fun z => if z.1 = x.1 then 0 else P.q2 x.2 z.2).sum).sum

def valueL (p : Params) (items : Items) (H : ℕ) : ℤ :=
  ([0, 1, 2, 3, 4].map fun t => ((phisL t).map fun φ =>
    let s := codeL H φ [] 0
    let its := items t s
    if its.isEmpty then 0 else termL (p.N - 1) t (polyOf p t s its) H φ).sum).sum

/-! ### `valueL` is `value` -/

def toL {t : ℕ} (φ : Fin t → Fin 5) : List ℕ := List.ofFn fun i => (φ i).val

theorem phisL_eq (t : ℕ) (ht : t < 5) : (phis t).map toL = phisL t := by
  interval_cases t <;> decide

theorem toL_snoc {t : ℕ} (φ : Fin t → Fin 5) (a : Fin 5) :
    toL (Fin.snoc φ a : Fin (t + 1) → Fin 5) = toL φ ++ [a.val] := by
  unfold toL
  rw [List.ofFn_succ', List.concat_eq_append]
  simp

theorem codeL_append (H : ℕ) (φ prev : List ℕ) (a u : ℕ) :
    codeL H (φ ++ [a]) prev u = codeL H φ prev u + extL H (prev ++ φ) a * 2 ^ tri (u + φ.length) := by
  induction φ generalizing prev u with
  | nil => simp [codeL]
  | cons b rest ih =>
    simp only [List.cons_append, codeL, ih, List.append_assoc, List.singleton_append,
      List.length_cons]
    rw [show u + 1 + rest.length = u + (rest.length + 1) by omega]
    simp only [List.nil_append]
    ring

theorem sub_eq_codeL (H : ℕ) : ∀ (t : ℕ) (φ : Fin t → Fin 5),
    sub t (fun i => φ i) H = codeL H (toL φ) [] 0 := by
  intro t
  induction t with
  | zero => intro φ; rfl
  | succ t ih =>
    intro φ
    have s : toL φ = toL (Fin.init φ) ++ [(φ (Fin.last t)).val] := by
      rw [← toL_snoc, Fin.snoc_init_self]
    have len : (toL (Fin.init φ)).length = t := by simp [toL]
    rw [s, codeL_append, sub]
    have i : (Fin.init fun i => φ i) = Fin.init φ := rfl
    rw [i]
    have e := ih (Fin.init φ)
    rw [e, len, Nat.zero_add, List.nil_append, mul_comm (2 ^ tri t)]
    congr 2
    unfold extL toL bitL
    rw [List.map_ofFn]
    rfl

theorem extH_eq (t : ℕ) (φ : Fin t → Fin 5) (a : Fin 5) (H : ℕ) :
    extH t φ a H = extL H (toL φ) a := by
  unfold extH extL toL bitL
  rw [List.map_ofFn]
  rfl

theorem sum_out {t : ℕ} (φ : Fin t → Fin 5) (f : ℕ → ℤ) :
    ∑ a ∈ out φ, f a.val = ((restL (toL φ)).map f).sum := by
  have e : restL (toL φ) = ((List.finRange 5).filter fun a => decide (a ∈ out φ)).map Fin.val := by
    have base : ([0, 1, 2, 3, 4] : List ℕ) = (List.finRange 5).map Fin.val := by decide
    unfold restL
    rw [base, List.filter_map]
    congr 1
    refine List.filter_congr fun a _ => ?_
    have : (a.val ∈ toL φ) ↔ ∃ i, φ i = a := by
      simp [toL, List.mem_ofFn, Fin.val_inj]
    rw [Bool.eq_iff_iff]
    simp [this, mem_out]
  have set : ((List.finRange 5).filter fun a => decide (a ∈ out φ)).toFinset = out φ := by
    ext a
    simp
  rw [e, List.map_map, ← set, List.sum_toFinset _ ((List.nodup_finRange 5).filter _), set]
  rfl

theorem sum_out_erase {t : ℕ} (φ : Fin t → Fin 5) (a : Fin 5) (ha : a ∈ out φ) (f : ℕ → ℤ) :
    ∑ b ∈ (out φ).erase a, f b.val
      = ((restL (toL φ)).map fun b => if b = a.val then 0 else f b).sum := by
  rw [← sum_out φ (fun b => if b = a.val then 0 else f b)]
  simp only [Fin.val_inj]
  rw [sum_ite, sum_const_zero, zero_add, filter_ne']

theorem term_eq (M : ℕ) (P : Poly) (t : ℕ) (φ : Fin t → Fin 5) (H : ℕ) :
    alpha0 M t * P.q0
        + alpha1 M t * (∑ a ∈ out φ, P.q1 (extH t φ a H))
        + alpha2 M t * (∑ a ∈ out φ, ∑ b ∈ (out φ).erase a,
            P.q2 (extH t φ a H) (extH t φ b H))
      = termL M t P H (toL φ) := by
  unfold termL
  simp only [extH_eq, List.map_map, Function.comp_def]
  congr 1
  · congr 2
    exact sum_out φ (fun a => P.q1 (extL H (toL φ) a))
  · congr 1
    rw [← sum_out φ (fun a => ((restL (toL φ)).map fun b =>
      if b = a then 0 else P.q2 (extL H (toL φ) a) (extL H (toL φ) b)).sum)]
    exact sum_congr rfl fun a ha =>
      sum_out_erase φ a ha (fun b => P.q2 (extL H (toL φ) a.val) (extL H (toL φ) b))

theorem sum_range_single (n s : ℕ) (h : s < n) (f : ℕ → ℤ) :
    ((List.range n).map fun x => if s = x then f x else 0).sum = f s := by
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range, sum_ite_eq]
  simp [h]

theorem sum_swap {α β : Type*} (l : List α) (l' : List β) (f : α → β → ℤ) :
    (l.map fun a => (l'.map (f a)).sum).sum = (l'.map fun b => (l.map fun a => f a b).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.sum_map_add, ih]

theorem sub_lt {k : ℕ} (t : ℕ) (π : Fin t → Fin k) (H : ℕ) : sub t π H < 2 ^ tri t := by
  induction t with
  | zero => simp [sub, tri]
  | succ t ih =>
    have h1 := ih (Fin.init π)
    have h2 := fromBits_lt
      (List.ofFn (fun j : Fin t => H.testBit (pos (π (Fin.last t)) (π j.castSucc))) ++
        [H.testBit (pos (π (Fin.last t)) (π (Fin.last t)))])
    simp only [List.length_append, List.length_ofFn, List.length_cons, List.length_nil,
      Nat.zero_add] at h2
    rw [sub, tri_succ, pow_add]
    calc _ < 2 ^ tri t + 2 ^ tri t * fromBits
          (List.ofFn (fun j : Fin t => H.testBit (pos (π (Fin.last t)) (π j.castSucc))) ++
            [H.testBit (pos (π (Fin.last t)) (π (Fin.last t)))]) := Nat.add_lt_add_right h1 _
      _ = 2 ^ tri t * (fromBits
          (List.ofFn (fun j : Fin t => H.testBit (pos (π (Fin.last t)) (π j.castSucc))) ++
            [H.testBit (pos (π (Fin.last t)) (π (Fin.last t)))]) + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h2

theorem value_eq (p : Params) (items : Items) (H : ℕ) :
    value (p.N - 1) (blocks p items) H = valueL p items H := by
  have five : List.range 5 = [0, 1, 2, 3, 4] := by decide
  unfold value blocks valueL
  rw [List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map, five]
  congr 1
  refine List.map_congr_left fun t ht => ?_
  have ht5 : t < 5 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    omega
  simp only [Function.comp_def, List.map_map, Block.value]
  rw [sum_swap, ← phisL_eq t ht5, List.map_map]
  congr 1
  refine List.map_congr_left fun φ _ => ?_
  simp only [Function.comp_apply]
  rw [sum_range_single _ _ (sub_lt t _ H) (fun s => alpha0 (p.N - 1) t * (polyOf p t s (items t s)).q0
      + alpha1 (p.N - 1) t * (∑ a ∈ out φ, (polyOf p t s (items t s)).q1 (extH t φ a H))
      + alpha2 (p.N - 1) t * (∑ a ∈ out φ, ∑ b ∈ (out φ).erase a,
          (polyOf p t s (items t s)).q2 (extH t φ a H) (extH t φ b H))),
    term_eq, sub_eq_codeL]
  split
  · next e =>
    rw [List.isEmpty_iff] at e
    rw [e]
    have z : polyOf p t (codeL H (toL φ) [] 0) [] = ⟨0, fun _ => 0, fun _ _ => 0⟩ := by
      unfold polyOf qform
      simp
    rw [z]
    unfold termL
    simp [Function.comp_def, List.map_const', List.sum_replicate]
  · rfl

end LeapsInBounds.Proofs.BookRamseyRooted
