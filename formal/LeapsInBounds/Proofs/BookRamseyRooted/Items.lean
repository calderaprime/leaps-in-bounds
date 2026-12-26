module

public import LeapsInBounds.Proofs.BookRamseyRooted.Sound

@[expose] public section

/-! The certificate items. Each one is `y * a * b` for two linear forms `a`, `b`
in the numbers of outside vertices of each kind, and is nonnegative (or zero)
for every embedding of its type into a colouring without the two books. -/

open Finset

namespace LeapsInBounds.Proofs.BookRamseyRooted

/-- A two-coloured graph on the vertices other than the root: `c` marks the red
neighbours of the root, `adj` the red edges. -/
structure Good (V : Type*) [Fintype V] [DecidableEq V] (c : V → Bool) (adj : V → V → Bool)
    (m n d lo hi : ℕ) : Prop where
  symm : ∀ x y, adj x y = adj y x
  irrefl : ∀ x, adj x x = false
  reds : (univ.filter fun x => c x = true).card = d
  degHi : ∀ x, (c x).toNat + (univ.filter fun y => adj x y = true).card ≤ hi
  degLo : ∀ x, lo ≤ (c x).toNat + (univ.filter fun y => adj x y = true).card
  rootRed : ∀ x, c x = true → (univ.filter fun y => c y = true ∧ adj x y = true).card + 1 ≤ m
  rootBlue : ∀ x, c x = false →
    (univ.filter fun y => y ≠ x ∧ c y = false ∧ adj x y = false).card + 1 ≤ n
  red : ∀ x y, adj x y = true →
    (univ.filter fun z => adj x z = true ∧ adj y z = true).card + (c x && c y).toNat + 1 ≤ m
  blue : ∀ x y, x ≠ y → adj x y = false →
    (univ.filter fun z => z ≠ x ∧ z ≠ y ∧ adj x z = false ∧ adj y z = false).card
      + (!c x && !c y).toNat + 1 ≤ n

structure Params where
  m : ℕ
  n : ℕ
  N : ℕ
  d : ℕ
  lo : ℕ
  hi : ℕ

inductive Con where
  | deg (u : ℕ)
  | mindeg (u : ℕ)
  | rootred (u : ℕ)
  | rootblue (u : ℕ)
  | red (u w : ℕ)
  | blue (u w : ℕ)

/-- Colour and adjacency of the type, read from its code. -/
def colS (sig u : ℕ) : Bool := !sig.testBit (pos u u)
def adjS (sig u x : ℕ) : Bool := sig.testBit (pos u x)

/-- Colour and adjacency of an outside vertex with extension code `e`. -/
def colE (t e : ℕ) : Bool := !e.testBit t
def adjE (e j : ℕ) : Bool := e.testBit j

def cnt (t : ℕ) (p : ℕ → Bool) : ℕ := (univ.filter fun x : Fin t => p x = true).card

def Con.ok (t sig : ℕ) : Con → Bool
  | .deg u => decide (u < t)
  | .mindeg u => decide (u < t)
  | .rootred u => decide (u < t) && colS sig u
  | .rootblue u => decide (u < t) && !colS sig u
  | .red u w => decide (u < t) && decide (w < t) && decide (u ≠ w) && adjS sig u w
  | .blue u w => decide (u < t) && decide (w < t) && decide (u ≠ w) && !adjS sig u w

def Con.cap (p : Params) (t sig : ℕ) : Con → ℤ
  | .deg u => (p.hi : ℤ) - (colS sig u).toNat - cnt t (fun x => decide (x ≠ u) && adjS sig u x)
  | .mindeg u => (colS sig u).toNat + cnt t (fun x => decide (x ≠ u) && adjS sig u x) - (p.lo : ℤ)
  | .rootred u => (p.m : ℤ) - 1 - cnt t (fun x => decide (x ≠ u) && adjS sig u x && colS sig x)
  | .rootblue u => (p.n : ℤ) - 1 - cnt t (fun x => decide (x ≠ u) && !adjS sig u x && !colS sig x)
  | .red u w => (p.m : ℤ) - 1
      - cnt t (fun x => decide (x ≠ u) && decide (x ≠ w) && adjS sig u x && adjS sig w x)
      - (colS sig u && colS sig w).toNat
  | .blue u w => (p.n : ℤ) - 1
      - cnt t (fun x => decide (x ≠ u) && decide (x ≠ w) && !adjS sig u x && !adjS sig w x)
      - (!colS sig u && !colS sig w).toNat

/-- Which outside vertices the linear form counts. -/
def Con.sel (t e : ℕ) : Con → Bool
  | .deg u => adjE e u
  | .mindeg u => adjE e u
  | .rootred u => colE t e && adjE e u
  | .rootblue u => !colE t e && !adjE e u
  | .red u w => adjE e u && adjE e w
  | .blue u w => !adjE e u && !adjE e w

def Con.sign : Con → ℤ
  | .mindeg _ => 1
  | _ => -1

abbrev Vec := ℕ → ℤ

def Con.vec (p : Params) (t sig : ℕ) (g : Con) : Vec := fun i =>
  if i = 0 then g.cap p t sig else if g.sel t (i - 1) then g.sign else 0

def basis (e : ℕ) : Vec := fun i => if i = e then 1 else 0

inductive Item where
  | lin (y : ℕ) (e : ℕ) (g : Con)
  | prod (y : ℕ) (g h : Con)
  | gap (y : ℕ) (a0 : ℤ) (a : List ℤ)
  | sos (y : ℕ) (v : List ℤ)
  | sizeA (y : ℤ) (e : ℕ)
  | sizeB (y : ℤ) (e : ℕ)

def sizeAVec (p : Params) (t sig : ℕ) : Vec := fun i =>
  if i = 0 then (p.d : ℤ) - cnt t (fun x => colS sig x)
  else if colE t (i - 1) then -1 else 0

def sizeBVec (p : Params) (t sig : ℕ) : Vec := fun i =>
  if i = 0 then ((p.N - 1 : ℕ) : ℤ) - p.d - cnt t (fun x => !colS sig x)
  else if colE t (i - 1) then 0 else -1

def listVec (a0 : ℤ) (a : List ℤ) : Vec := fun i => if i = 0 then a0 else a.getD (i - 1) 0

def Item.weight : Item → ℤ
  | .lin y _ _ => y
  | .prod y _ _ => y
  | .gap y _ _ => y
  | .sos y _ => y
  | .sizeA y _ => y
  | .sizeB y _ => y

def Item.left (p : Params) (t sig : ℕ) : Item → Vec
  | .lin _ e _ => basis e
  | .prod _ g _ => g.vec p t sig
  | .gap _ a0 a => listVec a0 a
  | .sos _ v => listVec 0 v
  | .sizeA _ _ => sizeAVec p t sig
  | .sizeB _ _ => sizeBVec p t sig

def Item.right (p : Params) (t sig : ℕ) : Item → Vec
  | .lin _ _ g => g.vec p t sig
  | .prod _ _ h => h.vec p t sig
  | .gap _ a0 a => listVec (a0 - 1) a
  | .sos _ v => listVec 0 v
  | .sizeA _ e => basis e
  | .sizeB _ e => basis e

/-- For four placed vertices only one vertex is left, so the item must be linear. -/
def Item.ok (t sig : ℕ) : Item → Bool
  | .lin _ e g => g.ok t sig && (decide (t ≤ 3) || decide (e = 0))
  | .prod _ g h => g.ok t sig && h.ok t sig && decide (t ≤ 3)
  | .gap _ _ _ => decide (t ≤ 3)
  | .sos _ _ => decide (t ≤ 3)
  | .sizeA _ e => decide (t ≤ 3) || decide (e = 0)
  | .sizeB _ e => decide (t ≤ 3) || decide (e = 0)

section
variable {V : Type*} [Fintype V] [DecidableEq V] {c : V → Bool} {adj : V → V → Bool}

def form (c : V → Bool) (adj : V → V → Bool) (a : Vec) {t : ℕ} (ψ : Fin t → V) : ℤ :=
  a 0 + ∑ w ∈ out ψ, a (blk c adj ψ w + 1)

theorem form_basis_nonneg (e : ℕ) {t : ℕ} (ψ : Fin t → V) : 0 ≤ form c adj (basis e) ψ := by
  refine add_nonneg ?_ (sum_nonneg fun w _ => ?_)
  · unfold basis; split <;> decide
  · unfold basis; split <;> decide

theorem form_ind (cap s : ℤ) (q : ℕ → Bool) {t : ℕ} (ψ : Fin t → V) :
    form c adj (fun i => if i = 0 then cap else if q (i - 1) then s else 0) ψ
      = cap + s * ((out ψ).filter fun w => q (blk c adj ψ w) = true).card := by
  unfold form
  simp only [ite_eq_left, Nat.add_sub_cancel, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    ite_false]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

/-- Split a count over all vertices into the placed ones and the others. -/
theorem card_split {t : ℕ} {ψ : Fin t → V} (hψ : Function.Injective ψ) (q : V → Prop)
    [DecidablePred q] :
    (univ.filter q).card = (univ.filter fun x => q (ψ x)).card + ((out ψ).filter q).card := by
  have e : (univ.filter fun x => q (ψ x)).card = ((univ.image ψ).filter q).card := by
    rw [filter_image, card_image_of_injective _ hψ]
  have d : (out ψ).filter q = univ.filter q \ (univ.image ψ).filter q := by
    ext w
    simp only [out, mem_filter, mem_sdiff, mem_univ, true_and]
    tauto
  rw [e, d, add_comm, card_sdiff_add_card_eq_card (filter_subset_filter _ (subset_univ _))]

variable {m n d lo hi : ℕ} (G : Good V c adj m n d lo hi)
include G

theorem adj_blk {t : ℕ} (ψ : Fin t → V) (w : V) {u : ℕ} (hu : u < t) :
    adj (ψ ⟨u, hu⟩) w = adjE (blk c adj ψ w) u := by
  rw [adjE, testBit_blk c adj ψ w ⟨u, hu⟩, G.symm]

omit G in
theorem col_blk {t : ℕ} (ψ : Fin t → V) (w : V) : c w = colE t (blk c adj ψ w) := by
  rw [colE, testBit_blk_self, Bool.not_not]

theorem col_type {t : ℕ} (ψ : Fin t → V) {sig : ℕ} (h : code c adj t ψ = sig) {u : ℕ}
    (hu : u < t) : c (ψ ⟨u, hu⟩) = colS sig u := by
  have := testBit_code c adj G.symm t ψ ⟨u, hu⟩ ⟨u, hu⟩
  rw [ite_eq_left rfl, h] at this
  simp only at this
  rw [colS, this, Bool.not_not]

theorem adj_type {t : ℕ} (ψ : Fin t → V) {sig : ℕ} (h : code c adj t ψ = sig) {u x : ℕ}
    (hu : u < t) (hx : x < t) (ne : x ≠ u) : adj (ψ ⟨u, hu⟩) (ψ ⟨x, hx⟩) = adjS sig u x := by
  have := testBit_code c adj G.symm t ψ ⟨u, hu⟩ ⟨x, hx⟩
  rw [ite_eq_right (by simp [Fin.ext_iff, Ne.symm ne]), h] at this
  simp only at this
  rw [adjS, this]

theorem count_type {t : ℕ} {ψ : Fin t → V} (hψ : Function.Injective ψ) (q : V → Prop)
    [DecidablePred q] (p : ℕ → Bool) (h : ∀ x : Fin t, q (ψ x) ↔ p x = true) :
    (univ.filter q).card = cnt t p + ((out ψ).filter q).card := by
  rw [card_split hψ q, cnt]
  congr 2
  exact filter_congr fun x _ => h x

theorem con_nonneg (p : Params) (hm : p.m = m) (hn : p.n = n) (hlo : p.lo = lo) (hhi : p.hi = hi)
    {t sig : ℕ} {ψ : Fin t → V} (hψ : Function.Injective ψ) (h : code c adj t ψ = sig)
    (g : Con) (ok : g.ok t sig = true) : 0 ≤ form c adj (g.vec p t sig) ψ := by
  unfold Con.vec
  rw [form_ind (c := c) (adj := adj) (g.cap p t sig) g.sign (fun e => g.sel t e) ψ]
  cases g with
  | deg u =>
    simp only [Con.ok, decide_eq_true_eq] at ok
    have tot := count_type G hψ (fun y => adj (ψ ⟨u, ok⟩) y = true)
      (fun x => decide (x ≠ u) && adjS sig u x) (fun x => by
        by_cases e : (x : ℕ) = u
        · have : ψ x = ψ ⟨u, ok⟩ := congrArg ψ (Fin.ext e)
          simp [this, G.irrefl, e]
        · have := adj_type G ψ h ok x.isLt e
          simp [e, this])
    have out_eq : (out ψ).filter (fun w => Con.sel t (blk c adj ψ w) (.deg u) = true)
        = (out ψ).filter (fun y => adj (ψ ⟨u, ok⟩) y = true) :=
      filter_congr fun w _ => by rw [Con.sel, adj_blk G ψ w ok]
    have hd := G.degHi (ψ ⟨u, ok⟩)
    rw [col_type G ψ h ok, tot] at hd
    rw [out_eq]
    simp only [Con.cap, Con.sign, hhi]
    omega
  | mindeg u =>
    simp only [Con.ok, decide_eq_true_eq] at ok
    have tot := count_type G hψ (fun y => adj (ψ ⟨u, ok⟩) y = true)
      (fun x => decide (x ≠ u) && adjS sig u x) (fun x => by
        by_cases e : (x : ℕ) = u
        · have : ψ x = ψ ⟨u, ok⟩ := congrArg ψ (Fin.ext e)
          simp [this, G.irrefl, e]
        · have := adj_type G ψ h ok x.isLt e
          simp [e, this])
    have out_eq : (out ψ).filter (fun w => Con.sel t (blk c adj ψ w) (.mindeg u) = true)
        = (out ψ).filter (fun y => adj (ψ ⟨u, ok⟩) y = true) :=
      filter_congr fun w _ => by rw [Con.sel, adj_blk G ψ w ok]
    have hd := G.degLo (ψ ⟨u, ok⟩)
    rw [col_type G ψ h ok, tot] at hd
    rw [out_eq]
    simp only [Con.cap, Con.sign, hlo]
    omega
  | rootred u =>
    simp only [Con.ok, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨hu, hc⟩ := ok
    have tot := count_type G hψ (fun y => c y = true ∧ adj (ψ ⟨u, hu⟩) y = true)
      (fun x => decide (x ≠ u) && adjS sig u x && colS sig x) (fun x => by
        by_cases e : (x : ℕ) = u
        · have : ψ x = ψ ⟨u, hu⟩ := congrArg ψ (Fin.ext e)
          simp [this, G.irrefl, e]
        · have a := adj_type G ψ h hu x.isLt e
          have b := col_type G ψ h x.isLt
          simp only [Fin.eta] at a b
          simp [e, a, b, and_comm])
    have out_eq : (out ψ).filter (fun w => Con.sel t (blk c adj ψ w) (.rootred u) = true)
        = (out ψ).filter (fun y => c y = true ∧ adj (ψ ⟨u, hu⟩) y = true) :=
      filter_congr fun w _ => by
        rw [Con.sel, adj_blk G ψ w hu, col_blk (c := c) (adj := adj) ψ w, Bool.and_eq_true]
    have hd := G.rootRed (ψ ⟨u, hu⟩) (by rw [col_type G ψ h hu]; exact hc)
    rw [tot] at hd
    rw [out_eq]
    simp only [Con.cap, Con.sign, hm]
    omega
  | rootblue u =>
    simp only [Con.ok, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at ok
    obtain ⟨hu, hc⟩ := ok
    have tot := count_type G hψ
      (fun y => y ≠ ψ ⟨u, hu⟩ ∧ c y = false ∧ adj (ψ ⟨u, hu⟩) y = false)
      (fun x => decide (x ≠ u) && !adjS sig u x && !colS sig x) (fun x => by
        by_cases e : (x : ℕ) = u
        · have : ψ x = ψ ⟨u, hu⟩ := congrArg ψ (Fin.ext e)
          simp [this, e]
        · have a := adj_type G ψ h hu x.isLt e
          have b := col_type G ψ h x.isLt
          simp only [Fin.eta] at a b
          have ne : ψ x ≠ ψ ⟨u, hu⟩ := fun q => e (congrArg Fin.val (hψ q))
          simp [e, ne, a, b, and_comm])
    have out_eq : (out ψ).filter (fun w => Con.sel t (blk c adj ψ w) (.rootblue u) = true)
        = (out ψ).filter (fun y => y ≠ ψ ⟨u, hu⟩ ∧ c y = false ∧ adj (ψ ⟨u, hu⟩) y = false) :=
      filter_congr fun w hw => by
        have ne : w ≠ ψ ⟨u, hu⟩ := fun q => (mem_out.mp hw) _ q.symm
        rw [Con.sel, adj_blk G ψ w hu, col_blk (c := c) (adj := adj) ψ w, Bool.and_eq_true,
          Bool.not_eq_true', Bool.not_eq_true']
        simp [ne]
    have hd := G.rootBlue (ψ ⟨u, hu⟩) (by rw [col_type G ψ h hu]; exact hc)
    rw [tot] at hd
    rw [out_eq]
    simp only [Con.cap, Con.sign, hn]
    omega
  | red u w =>
    simp only [Con.ok, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨hu, hw⟩, huw⟩, ha⟩ := ok
    have tot := count_type G hψ
      (fun z => adj (ψ ⟨u, hu⟩) z = true ∧ adj (ψ ⟨w, hw⟩) z = true)
      (fun x => decide (x ≠ u) && decide (x ≠ w) && adjS sig u x && adjS sig w x) (fun x => by
        by_cases e : (x : ℕ) = u
        · have : ψ x = ψ ⟨u, hu⟩ := congrArg ψ (Fin.ext e)
          simp [this, G.irrefl, e]
        by_cases f : (x : ℕ) = w
        · have : ψ x = ψ ⟨w, hw⟩ := congrArg ψ (Fin.ext f)
          simp [this, G.irrefl, f]
        have a := adj_type G ψ h hu x.isLt e
        have b := adj_type G ψ h hw x.isLt f
        simp only [Fin.eta] at a b
        simp [e, f, a, b])
    have out_eq : (out ψ).filter (fun z => Con.sel t (blk c adj ψ z) (.red u w) = true)
        = (out ψ).filter (fun z => adj (ψ ⟨u, hu⟩) z = true ∧ adj (ψ ⟨w, hw⟩) z = true) :=
      filter_congr fun z _ => by
        rw [Con.sel, adj_blk G ψ z hu, adj_blk G ψ z hw, Bool.and_eq_true]
    have hd := G.red (ψ ⟨u, hu⟩) (ψ ⟨w, hw⟩)
      (by rw [adj_type G ψ h hu hw (Ne.symm huw)]; exact ha)
    rw [tot, col_type G ψ h hu, col_type G ψ h hw] at hd
    rw [out_eq]
    simp only [Con.cap, Con.sign, hm]
    omega
  | blue u w =>
    simp only [Con.ok, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at ok
    obtain ⟨⟨⟨hu, hw⟩, huw⟩, ha⟩ := ok
    have tot := count_type G hψ
      (fun z => z ≠ ψ ⟨u, hu⟩ ∧ z ≠ ψ ⟨w, hw⟩ ∧ adj (ψ ⟨u, hu⟩) z = false
        ∧ adj (ψ ⟨w, hw⟩) z = false)
      (fun x => decide (x ≠ u) && decide (x ≠ w) && !adjS sig u x && !adjS sig w x) (fun x => by
        by_cases e : (x : ℕ) = u
        · have : ψ x = ψ ⟨u, hu⟩ := congrArg ψ (Fin.ext e)
          simp [this, e]
        by_cases f : (x : ℕ) = w
        · have : ψ x = ψ ⟨w, hw⟩ := congrArg ψ (Fin.ext f)
          simp [this, f]
        have a := adj_type G ψ h hu x.isLt e
        have b := adj_type G ψ h hw x.isLt f
        simp only [Fin.eta] at a b
        have n1 : ψ x ≠ ψ ⟨u, hu⟩ := fun q => e (congrArg Fin.val (hψ q))
        have n2 : ψ x ≠ ψ ⟨w, hw⟩ := fun q => f (congrArg Fin.val (hψ q))
        simp [e, f, n1, n2, a, b])
    have out_eq : (out ψ).filter (fun z => Con.sel t (blk c adj ψ z) (.blue u w) = true)
        = (out ψ).filter (fun z => z ≠ ψ ⟨u, hu⟩ ∧ z ≠ ψ ⟨w, hw⟩ ∧ adj (ψ ⟨u, hu⟩) z = false
            ∧ adj (ψ ⟨w, hw⟩) z = false) :=
      filter_congr fun z hz => by
        have n1 : z ≠ ψ ⟨u, hu⟩ := fun q => (mem_out.mp hz) _ q.symm
        have n2 : z ≠ ψ ⟨w, hw⟩ := fun q => (mem_out.mp hz) _ q.symm
        rw [Con.sel, adj_blk G ψ z hu, adj_blk G ψ z hw, Bool.and_eq_true,
          Bool.not_eq_true', Bool.not_eq_true']
        simp [n1, n2]
    have ne : ψ ⟨u, hu⟩ ≠ ψ ⟨w, hw⟩ := fun q => huw (congrArg Fin.val (hψ q))
    have hd := G.blue (ψ ⟨u, hu⟩) (ψ ⟨w, hw⟩) ne
      (by rw [adj_type G ψ h hu hw (Ne.symm huw)]; exact ha)
    rw [tot, col_type G ψ h hu, col_type G ψ h hw] at hd
    rw [out_eq]
    simp only [Con.cap, Con.sign, hn]
    omega

theorem sizeA_zero (p : Params) (hd : p.d = d) {t sig : ℕ} {ψ : Fin t → V}
    (hψ : Function.Injective ψ) (h : code c adj t ψ = sig) :
    form c adj (sizeAVec p t sig) ψ = 0 := by
  unfold sizeAVec
  rw [form_ind (c := c) (adj := adj) _ (-1) (fun e => colE t e) ψ]
  have tot := count_type G hψ (fun y => c y = true) (fun x => colS sig x)
    (fun x => by rw [col_type G ψ h x.isLt])
  have out_eq : (out ψ).filter (fun w => colE t (blk c adj ψ w) = true)
      = (out ψ).filter (fun y => c y = true) :=
    filter_congr fun w _ => by rw [← col_blk (c := c) (adj := adj) ψ w]
  have r := G.reds
  rw [tot] at r
  rw [out_eq, hd]
  omega

theorem sizeB_zero (p : Params) (hd : p.d = d) (hN : p.N - 1 = Fintype.card V) {t sig : ℕ}
    {ψ : Fin t → V} (hψ : Function.Injective ψ) (h : code c adj t ψ = sig) :
    form c adj (sizeBVec p t sig) ψ = 0 := by
  have e : form c adj (sizeBVec p t sig) ψ
      = (((p.N - 1 : ℕ) : ℤ) - p.d - cnt t (fun x => !colS sig x))
        + (-1) * ((out ψ).filter fun w => (!colE t (blk c adj ψ w)) = true).card := by
    rw [← form_ind (c := c) (adj := adj) (((p.N - 1 : ℕ) : ℤ) - p.d - cnt t (fun x => !colS sig x))
      (-1) (fun e => !colE t e) ψ]
    unfold sizeBVec form
    congr 1
    refine sum_congr rfl fun w _ => ?_
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
    cases colE t (blk c adj ψ w) <;> rfl
  rw [e]
  have tot := count_type G hψ (fun y => c y = false) (fun x => !colS sig x)
    (fun x => by rw [col_type G ψ h x.isLt, Bool.not_eq_true'])
  have out_eq : (out ψ).filter (fun w => (!colE t (blk c adj ψ w)) = true)
      = (out ψ).filter (fun y => c y = false) :=
    filter_congr fun w _ => by
      rw [← col_blk (c := c) (adj := adj) ψ w, Bool.not_eq_true']
  have split := card_filter_add_card_filter_not (s := (univ : Finset V)) (fun y => c y = true)
  have nf : (univ.filter fun y : V => ¬ c y = true) = univ.filter fun y => c y = false :=
    filter_congr fun y _ => by rw [Bool.not_eq_true]
  rw [nf, G.reds, card_univ, tot] at split
  rw [out_eq, hd, hN]
  omega

theorem item_nonneg (p : Params) (hm : p.m = m) (hn : p.n = n) (hd : p.d = d) (hlo : p.lo = lo)
    (hhi : p.hi = hi) (hN : p.N - 1 = Fintype.card V) {t sig : ℕ} {ψ : Fin t → V}
    (hψ : Function.Injective ψ) (h : code c adj t ψ = sig) (it : Item)
    (ok : it.ok t sig = true) :
    0 ≤ it.weight * form c adj (it.left p t sig) ψ * form c adj (it.right p t sig) ψ := by
  have con := fun g ok => con_nonneg G p hm hn hlo hhi hψ h g ok
  cases it with
  | lin y e g =>
    simp only [Item.ok, Bool.and_eq_true] at ok
    exact mul_nonneg (mul_nonneg (Int.natCast_nonneg _) (form_basis_nonneg e ψ)) (con g ok.1)
  | prod y g g' =>
    simp only [Item.ok, Bool.and_eq_true] at ok
    exact mul_nonneg (mul_nonneg (Int.natCast_nonneg _) (con g ok.1.1)) (con g' ok.1.2)
  | gap y a0 a =>
    simp only [Item.weight, Item.left, Item.right]
    have e : form c adj (listVec (a0 - 1) a) ψ = form c adj (listVec a0 a) ψ - 1 := by
      unfold form listVec
      simp only [ite_true, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
        Nat.add_sub_cancel]
      ring
    rw [e, mul_assoc]
    refine mul_nonneg (Int.natCast_nonneg _) ?_
    generalize form c adj (listVec a0 a) ψ = L
    rcases le_or_gt L 0 with l | l
    · exact mul_nonneg_of_nonpos_of_nonpos l (by omega)
    · exact mul_nonneg (by omega) (by omega)
  | sos y v =>
    simp only [Item.weight, Item.left, Item.right]
    rw [mul_assoc]
    exact mul_nonneg (Int.natCast_nonneg _) (mul_self_nonneg _)
  | sizeA y e =>
    simp only [Item.weight, Item.left, Item.right]
    rw [sizeA_zero G p hd hψ h, mul_zero, zero_mul]
  | sizeB y e =>
    simp only [Item.weight, Item.left, Item.right]
    rw [sizeB_zero G p hd hN hψ h, mul_zero, zero_mul]

end

/-! ### From items to a block -/

def qform (p : Params) (t sig : ℕ) (items : List Item) (i j : ℕ) : ℤ :=
  (items.map fun it => it.weight * it.left p t sig i * it.right p t sig j).sum

def polyOf (p : Params) (t sig : ℕ) (items : List Item) : Poly :=
  { q0 := qform p t sig items 0 0
    q1 := fun e => qform p t sig items 0 (e + 1) + qform p t sig items (e + 1) 0
            + qform p t sig items (e + 1) (e + 1)
    q2 := fun e e' => qform p t sig items (e + 1) (e' + 1) }

section
variable {V : Type*} [Fintype V] [DecidableEq V] {c : V → Bool} {adj : V → V → Bool}

theorem polyOf_nil (p : Params) (t sig : ℕ) (ψ : Fin t → V) :
    (polyOf p t sig []).val c adj ψ = 0 := by
  simp [polyOf, qform, Poly.val]

theorem polyOf_cons (p : Params) (t sig : ℕ) (it : Item) (items : List Item) (ψ : Fin t → V) :
    (polyOf p t sig (it :: items)).val c adj ψ
      = it.weight * form c adj (it.left p t sig) ψ * form c adj (it.right p t sig) ψ
        + (polyOf p t sig items).val c adj ψ := by
  set a := it.left p t sig with ha
  set b := it.right p t sig with hb
  set y := it.weight with hy
  have q : ∀ i j, qform p t sig (it :: items) i j = y * a i * b j + qform p t sig items i j :=
    fun i j => rfl
  have key : y * form c adj a ψ * form c adj b ψ
      = y * a 0 * b 0
        + (∑ w ∈ out ψ, (y * a 0 * b (blk c adj ψ w + 1) + y * a (blk c adj ψ w + 1) * b 0
            + y * a (blk c adj ψ w + 1) * b (blk c adj ψ w + 1)))
        + ∑ w ∈ out ψ, ∑ w' ∈ (out ψ).erase w,
            y * a (blk c adj ψ w + 1) * b (blk c adj ψ w' + 1) := by
    have sq : ∀ f g : V → ℤ, (∑ w ∈ out ψ, f w) * (∑ w ∈ out ψ, g w)
        = (∑ w ∈ out ψ, f w * g w) + ∑ w ∈ out ψ, ∑ w' ∈ (out ψ).erase w, f w * g w' := by
      intro f g
      rw [sum_mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun w hw => (add_sum_erase _ (fun w' => f w * g w') hw).symm
    have s := sq (fun w => a (blk c adj ψ w + 1)) (fun w => b (blk c adj ψ w + 1))
    have e1 : ∑ w ∈ out ψ, ∑ w' ∈ (out ψ).erase w,
          y * a (blk c adj ψ w + 1) * b (blk c adj ψ w' + 1)
        = y * ∑ w ∈ out ψ, ∑ w' ∈ (out ψ).erase w,
          a (blk c adj ψ w + 1) * b (blk c adj ψ w' + 1) := by
      rw [mul_sum]
      refine sum_congr rfl fun w _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun w' _ => by ring
    have e2 : ∑ w ∈ out ψ, (y * a 0 * b (blk c adj ψ w + 1) + y * a (blk c adj ψ w + 1) * b 0
          + y * a (blk c adj ψ w + 1) * b (blk c adj ψ w + 1))
        = y * a 0 * (∑ w ∈ out ψ, b (blk c adj ψ w + 1))
          + y * b 0 * (∑ w ∈ out ψ, a (blk c adj ψ w + 1))
          + y * ∑ w ∈ out ψ, a (blk c adj ψ w + 1) * b (blk c adj ψ w + 1) := by
      rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun w _ => by ring
    rw [e1, e2]
    unfold form
    linear_combination y * s
  rw [key]
  unfold polyOf Poly.val
  dsimp only
  simp only [q, sum_add_distrib]
  ring

theorem polyOf_nonneg (p : Params) (t sig : ℕ) (items : List Item) (ψ : Fin t → V)
    (h : ∀ it ∈ items,
      0 ≤ it.weight * form c adj (it.left p t sig) ψ * form c adj (it.right p t sig) ψ) :
    0 ≤ (polyOf p t sig items).val c adj ψ := by
  induction items with
  | nil => rw [polyOf_nil]
  | cons it items ih =>
    rw [polyOf_cons]
    exact add_nonneg (h it (List.mem_cons_self ..))
      (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

end

/-- A block passes if all its items are admissible; with four placed vertices
every admissible item is linear. -/
def blockOk (t sig : ℕ) (items : List Item) : Bool :=
  decide (t ≤ 4) && items.all fun it => it.ok t sig

theorem qform_four (p : Params) (sig : ℕ) (items : List Item)
    (ok : ∀ it ∈ items, it.ok 4 sig = true) (i j : ℕ) :
    qform p 4 sig items (i + 1) (j + 1) = 0 := by
  unfold qform
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hx
  have h := ok it hit
  have z : it.left p 4 sig (i + 1) = 0 ∨ it.right p 4 sig (j + 1) = 0 := by
    cases it with
    | lin y e g =>
      simp only [Item.ok, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      have e0 : e = 0 := by omega
      left
      simp [Item.left, basis, e0]
    | prod y g g' => simp [Item.ok] at h
    | gap y a0 a => simp [Item.ok] at h
    | sos y v => simp [Item.ok] at h
    | sizeA y e =>
      simp only [Item.ok, Bool.or_eq_true, decide_eq_true_eq] at h
      have e0 : e = 0 := by omega
      right
      simp [Item.right, basis, e0]
    | sizeB y e =>
      simp only [Item.ok, Bool.or_eq_true, decide_eq_true_eq] at h
      have e0 : e = 0 := by omega
      right
      simp [Item.right, basis, e0]
  rcases z with z | z <;> rw [z] <;> ring

end LeapsInBounds.Proofs.BookRamseyRooted
