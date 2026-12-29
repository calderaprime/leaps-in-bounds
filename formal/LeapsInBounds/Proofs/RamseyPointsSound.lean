import LeapsInBounds.Proofs.RamseyPointsCheck
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Tactic.Positivity

/-!
# The checker of `RamseyPointsCheck` is sound
-/

namespace LeapsInBounds.Proofs.RamseyPoints

open Finset LeapsInBounds.Proofs.RamseyCounting

/-! ### Bounds of terms -/

lemma field_lt (a p : ℕ) : field a p < 2 ^ 24 := Nat.mod_lt _ (by positivity)

lemma ind_le (r b t p : ℕ) : ind r b t p ≤ 1 := by unfold ind; split_ifs <;> omega

section Values
variable {r b : ℕ} {k : Fin r → ℕ} {n : ℕ} {U : (Fin r → ℕ) → ℕ}

lemma item_bound (ρ : ℕ) (it : Item) :
    (∀ t ∈ it.pos r b k n U ρ, ∀ p q, t.β p * t.γ q ≤ t.B) ∧
      ∀ t ∈ it.neg r b k n U ρ, ∀ p q, t.β p * t.γ q ≤ t.B := by
  have h1 : ∀ a p q, field a p * field a q ≤ 2 ^ 48 := fun a p q =>
    (Nat.mul_le_mul (field_lt a p).le (field_lt a q).le).trans (by norm_num)
  have h2 : ∀ a p, field a p * 1 ≤ 2 ^ 24 := fun a p => by rw [mul_one]; exact (field_lt a p).le
  have h2' : ∀ a p, 1 * field a p ≤ 2 ^ 24 := fun a p => by rw [one_mul]; exact (field_lt a p).le
  have h3 : ∀ t t' p q, ind r b t p * ind r b t' q ≤ 1 := fun t t' p q =>
    (Nat.mul_le_mul (ind_le r b t p) (ind_le r b t' q)).trans (by norm_num)
  have h4 : ∀ t p, ind r b t p * 1 ≤ 1 := fun t p => by rw [mul_one]; exact ind_le r b t p
  have h4' : ∀ t p, 1 * ind r b t p ≤ 1 := fun t p => by rw [one_mul]; exact ind_le r b t p
  cases it <;> constructor <;> intro t ht p q <;>
    simp only [Item.pos, Item.neg, List.mem_cons, List.not_mem_nil, or_false] at ht <;>
    rcases ht with rfl | rfl | rfl | rfl | rfl <;> simp only [one]
  all_goals first
    | exact h1 _ _ _
    | exact h2 _ _
    | exact h2' _ _
    | exact h3 _ _ _ _
    | exact h4 _ _
    | exact h4' _ _
    | (rw [mul_one]; exact h1 _ _ _)
    | (rw [one_mul]; exact h1 _ _ _)
    | (rw [mul_one]; exact h3 _ _ _ _)
    | (rw [one_mul]; exact h3 _ _ _ _)
    | exact le_rfl

/-- The value of an item at the patterns of two points. -/
def Item.fn (r b : ℕ) (k : Fin r → ℕ) (n : ℕ) (U : (Fin r → ℕ) → ℕ) (ρ : ℕ) (it : Item) (p q : ℕ) : ℤ :=
  (vals (it.pos r b k n U ρ) p q : ℤ) - vals (it.neg r b k n U ρ) p q

lemma vals_append (l l' : List Tm) (p q : ℕ) : vals (l ++ l') p q = vals l p q + vals l' p q := by
  simp [vals]

lemma block_vals (ρ : ℕ) (p q : ℕ) : ∀ l : List Item,
    (vals (l.flatMap (Item.pos r b k n U ρ)) p q : ℤ) - vals (l.flatMap (Item.neg r b k n U ρ)) p q =
      (l.map fun it => it.fn r b k n U ρ p q).sum
  | [] => by simp [vals]
  | it :: l => by
    have h := block_vals ρ p q l
    simp only [List.flatMap_cons, vals_append, List.map_cons, List.sum_cons, Nat.cast_add]
    rw [← h, Item.fn]
    ring

/-! ### The digits of a block -/

lemma geom (M : ℕ) : 2 ^ 127 * ((2 ^ (128 * M) - 1) / (2 ^ 128 - 1)) =
    ∑ i ∈ range M, 2 ^ 127 * 2 ^ (128 * i) := by
  rw [← mul_sum]
  refine congrArg _ ?_
  have h := Nat.geomSum_eq (m := 2 ^ 128) (by norm_num) M
  rw [← pow_mul] at h
  rw [← h]
  exact sum_congr rfl fun i _ => (pow_mul 2 128 i).symm

lemma dig_block {mask : ℕ} {B : Block} (h : B.ok r b k n U mask = true) {i : ℕ}
    (hi : i < r ^ b * r ^ b) :
    (dig (B.num r b k n U) i : ℤ) = 2 ^ 127 +
      (B.items.map fun it => it.fn r b k n U B.ρ (i % r ^ b) (i / r ^ b)).sum := by
  simp only [Block.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨_, h1⟩, h2⟩ := h
  have bd : ∀ (l : List Tm), (∀ t ∈ l, ∀ p q, t.β p * t.γ q ≤ t.B) → tops l < 2 ^ 127 →
      ∀ p q, vals l p q < 2 ^ 127 := fun l hl ht p q => (vals_le_tops l hl p q).trans_lt ht
  have b1 := bd _ (fun t ht => by
    obtain ⟨it, _, h⟩ := List.mem_flatMap.1 ht
    exact (item_bound B.ρ it).1 t h) h1
  have b2 := bd _ (fun t ht => by
    obtain ⟨it, _, h⟩ := List.mem_flatMap.1 ht
    exact (item_bound B.ρ it).2 t h) h2
  set vp := fun i => vals (B.pos r b k n U) (i % r ^ b) (i / r ^ b) with hvp
  set vn := fun i => vals (B.neg r b k n U) (i % r ^ b) (i / r ^ b) with hvn
  have key : B.num r b k n U =
      ∑ i ∈ range (r ^ b * r ^ b), (2 ^ 127 + vp i - vn i) * 2 ^ (128 * i) := by
    rw [Block.num, geom, encs_eq, encs_eq, ← sum_add_distrib]
    refine Nat.sub_eq_of_eq_add ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have := b2 (i % r ^ b) (i / r ^ b)
    rw [← add_mul, ← add_mul]
    refine congrArg (· * _) ?_
    simp only [hvp, hvn]
    omega
  rw [key, dig_sum (fun i => ?_) hi]
  · have h3 := b2 (i % r ^ b) (i / r ^ b)
    rw [Nat.cast_sub (by simp only [hvn]; omega), Nat.cast_add, add_sub_assoc]
    push_cast
    exact congrArg _ (block_vals B.ρ _ _ B.items)
  · have h3 := b1 (i % r ^ b) (i / r ^ b)
    simp only [hvp]
    have : (2 : ℕ) ^ 128 = 2 ^ 127 + 2 ^ 127 := by norm_num
    omega

/-- The value of a certificate at the code of the base and the patterns of two points. -/
def certVal (r b : ℕ) (k : Fin r → ℕ) (n : ℕ) (U : (Fin r → ℕ) → ℕ) (ρ p q : ℕ) : List Block → ℤ
  | [] => 0
  | B :: l => if ρ = B.ρ then (B.items.map fun it => it.fn r b k n U B.ρ p q).sum
      else certVal r b k n U ρ p q l

lemma pick_val {mask : ℕ} {ρ i : ℕ} (hi : i < r ^ b * r ^ b) : ∀ l : List Block,
    (∀ B ∈ l, B.ok r b k n U mask = true) →
    (dig (pick r b ρ (l.map fun B => (B.ρ, B.num r b k n U))) i : ℤ) =
      2 ^ 127 + certVal r b k n U ρ (i % r ^ b) (i / r ^ b) l
  | [], _ => by
    rw [List.map_nil, pick, geom, dig_sum (fun _ => by norm_num) hi, certVal]
    norm_num
  | B :: l, h => by
    rw [List.map_cons, pick, certVal]
    split_ifs with e
    · exact dig_block (h B List.mem_cons_self) hi
    · exact pick_val hi l fun B hB => h B (List.mem_cons_of_mem _ hB)

lemma certVal_mask {mask ρ p q : ℕ} (hm : inMask mask ρ = false) : ∀ l : List Block,
    (∀ B ∈ l, B.ok r b k n U mask = true) → certVal r b k n U ρ p q l = 0
  | [], _ => rfl
  | B :: l, h => by
    rw [certVal, ite_eq_right_iff.2, certVal_mask hm l fun B hB => h B (List.mem_cons_of_mem _ hB)]
    rintro rfl
    have := h B List.mem_cons_self
    simp only [Block.ok, Bool.and_eq_true] at this
    rw [this.1.1.1] at hm
    exact absurd hm (by decide)

lemma lookFast_val {mask i : ℕ} (hr : 0 < r) {l : List Block}
    (h : ∀ B ∈ l, B.ok r b k n U mask = true) :
    (lookFast r b mask (l.map fun B => (B.ρ, B.num r b k n U)) i : ℤ) =
      2 ^ 127 + certVal r b k n U (i / (r ^ b * r ^ b)) (i % (r ^ b * r ^ b) % r ^ b)
        (i % (r ^ b * r ^ b) / r ^ b) l := by
  rw [lookFast]
  split_ifs with e
  · exact pick_val (Nat.mod_lt _ (by positivity)) l h
  · rw [certVal_mask (by simpa using e) l h]
    norm_num

lemma encs_append (P : ℕ) : ∀ l l' : List Tm, encs P (l ++ l') = encs P l + encs P l'
  | [], l' => by simp [encs]
  | t :: l, l' => by
    have h := encs_append P l l'
    simp only [encs, List.cons_append, List.foldr_cons, force_eq] at h ⊢
    rw [h, add_assoc]

lemma encs_cons (P w B : ℕ) (β γ : ℕ → ℕ) (l : List Tm) :
    encs P (⟨w, β, γ, B⟩ :: l) = w * (vec P 1 β * vec P P γ) + encs P l := by
  simp only [encs, List.foldr_cons, force_eq, Tm.enc]

lemma encs_nil (P : ℕ) : encs P [] = 0 := rfl

lemma add_sq (F F' S S' O O' m m1 c : ℕ) :
    2 * m1 * (F * F') + (S * O' + (O * S' + 2 * m * (c * c) * (O * O'))) =
      2 * m1 * (F * F') + (1 * (S * O') + (1 * (O * S') + (2 * m * (c * c) * (O * O') + 0))) := by
  rw [one_mul, one_mul, add_zero]

lemma add_eq {α : Type} (P ρ x y : ℕ) (g : ℕ → ℕ → α) (it : Item) :
    it.add r b k n U P (vec P 1 one) (vec P P one) ρ x y g =
      g (x + encs P (it.pos r b k n U ρ)) (y + encs P (it.neg r b k n U ρ)) := by
  cases it with
  | sq a =>
    simp only [Item.add, Item.pos, Item.neg, force_eq, encs_cons, encs_nil]
    generalize vec P 1 (field a) = A
    generalize vec P P (field a) = A'
    generalize (vec P 1 fun p => field a p * field a p) = S
    generalize (vec P P fun p => field a p * field a p) = S'
    generalize vec P 1 one = O
    generalize vec P P one = O'
    generalize off = c
    rw [add_sq, mul_add]
    simp only [add_zero]
  | mul v t t' =>
    simp only [Item.add, Item.pos, Item.neg, force_eq, encs_cons, encs_nil, mul_add, add_zero,
      add_assoc]
  | slack v t t' =>
    simp only [Item.add, Item.pos, Item.neg, force_eq, encs_cons, encs_nil, mul_add, add_zero,
      add_assoc]

lemma addAll_eq {α : Type} (P ρ : ℕ) (g : ℕ → ℕ → α) : ∀ (l : List Item) (x y : ℕ),
    addAll r b k n U P (vec P 1 one) (vec P P one) ρ g x y l =
      g (x + encs P (l.flatMap (Item.pos r b k n U ρ))) (y + encs P (l.flatMap (Item.neg r b k n U ρ)))
  | [], x, y => by simp [addAll, encs]
  | it :: l, x, y => by
    rw [addAll, add_eq, addAll_eq P ρ g l, List.flatMap_cons, List.flatMap_cons, encs_append,
      encs_append, add_assoc, add_assoc]

lemma withTab_eq (f : List (ℕ × ℕ) → Bool) : ∀ l : List Block,
    withTab r b k n U f l = f (l.map fun B => (B.ρ, B.num r b k n U))
  | [] => rfl
  | B :: l => by
    rw [withTab, force_eq, force_eq, addAll_eq, force_eq, withTab_eq _ l, List.map_cons, zero_add,
      zero_add]
    rfl

end Values

/-! ### Packed indices -/

lemma pack_shift (l : List ℕ) (h : ∀ a ∈ l, a < 2 ^ 16) (F : ℕ → ℕ) :
    below (fun j => F ((pack l >>> (16 * j)) % 2 ^ 16)) l.length = (l.map F).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha := h a List.mem_cons_self
    rw [below_eq, List.length_cons, sum_range_succ', List.map_cons, List.sum_cons,
      ← ih fun a ha => h a (List.mem_cons_of_mem _ ha), below_eq, add_comm]
    refine congrArg₂ (· + ·) ?_ (sum_congr rfl fun j _ => ?_)
    · rw [mul_zero, Nat.shiftRight_zero, pack, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
    · rw [show 16 * (j + 1) = 16 + 16 * j by ring, Nat.shiftRight_add, pack,
        Nat.shiftRight_eq_div_pow (a + _) 16, Nat.add_mul_div_left _ _ (by positivity),
        Nat.div_eq_of_lt ha, zero_add]

lemma pack_add (f g : List ℕ → ℕ) (c : ℕ) : ∀ L : List (List ℕ),
    pack (L.map fun l => c * f l + g l) = c * pack (L.map f) + pack (L.map g)
  | [] => rfl
  | l :: L => by
    simp only [List.map_cons, pack, pack_add f g c L]
    ring

lemma pack_zero : ∀ L : List (List ℕ), pack (L.map fun _ => 0) = 0
  | [] => rfl
  | l :: L => by rw [List.map_cons, pack, pack_zero L, mul_zero, add_zero]

lemma patt_lin {r c : ℕ} (x y : ℕ → ℕ → ℕ) (u : ℕ) : ∀ l : List ℕ,
    patt r (fun i j => c * x i j + y i j) l u = c * patt r x l u + patt r y l u
  | [] => rfl
  | z :: l => by simp only [patt, patt_lin x y u l]; ring

lemma root_lin {r c : ℕ} (x y : ℕ → ℕ → ℕ) : ∀ l : List ℕ,
    root r (fun i j => c * x i j + y i j) l = c * root r x l + root r y l
  | [] => rfl
  | z :: l => by simp only [root, patt_lin, root_lin x y l]; ring

lemma idx_lin {r b c : ℕ} (x y : ℕ → ℕ → ℕ) (l : List ℕ) :
    idx r b (fun i j => c * x i j + y i j) l = c * idx r b x l + idx r b y l := by
  match l with
  | [] => rfl
  | [_] => rfl
  | w :: u :: z => simp only [idx, patt_lin, root_lin]; ring

lemma idx_zero {r b : ℕ} (l : List ℕ) : idx r b (fun _ _ => 0) l = 0 := by
  have h := idx_lin (r := r) (b := b) (c := 1) (fun _ _ => 0) (fun _ _ => 0) l
  change idx r b (fun _ _ => 0) l = 1 * idx r b (fun _ _ => 0) l + idx r b (fun _ _ => 0) l at h
  omega

/-- The coloring whose digits from place `e` on are those of `m`. -/
def part (r m e : ℕ) (n : ℕ) (i j : ℕ) : ℕ :=
  if e ≤ eno i j ∧ eno i j < e + n then digit r m (eno i j) else 0

lemma comb_eq {r b m : ℕ} : ∀ (n e : ℕ),
    comb r m ((List.range' e n).map (unit r b)) e =
      pack ((lists (b + 2) (b + 2)).map (idx r b (part r m e n)))
  | 0, e => by
    have h : part r m e 0 = fun _ _ => 0 := by
      funext i j
      exact ite_eq_right_iff.2 fun h => absurd h.2 (by omega)
    rw [h, List.range'_zero, List.map_nil, comb]
    rw [show idx r b (fun _ _ => 0) = fun _ => 0 from funext idx_zero]
    exact (pack_zero _).symm
  | n + 1, e => by
    rw [List.range'_succ, List.map_cons, comb, comb_eq n (e + 1), unit, ← pack_add]
    refine congrArg pack (List.map_congr_left fun l _ => ?_)
    rw [← idx_lin]
    refine congrArg (idx r b · l) ?_
    funext i j
    unfold part
    by_cases h : eno i j = e
    · rw [ite_eq_left_iff.2 fun h' => absurd h h', ite_eq_right_iff.2 fun h' => absurd h'.1 (by omega),
        ite_eq_left_iff.2 fun h' => absurd ⟨by omega, by omega⟩ h', h]
      ring
    · rw [ite_eq_right_iff.2 fun h' => absurd h' h, mul_zero, zero_add]
      by_cases h' : e ≤ eno i j ∧ eno i j < e + (n + 1)
      · rw [ite_eq_left_iff.2 fun h'' => absurd ⟨by omega, by omega⟩ h'',
          ite_eq_left_iff.2 fun h'' => absurd h' h'']
      · rw [ite_eq_right_iff.2 fun h'' => absurd ⟨by omega, by omega⟩ h',
          ite_eq_right_iff.2 fun h'' => absurd h'' h']

lemma tri_mono {a c : ℕ} (h : a < c) : tri a + a ≤ tri c := by
  induction c with
  | zero => omega
  | succ c ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
    · have := ih h
      simp only [tri]
      omega
    · subst h
      exact le_rfl

lemma eno_lt {N i j : ℕ} (hi : i < N) (hj : j < N) : eno i j < tri N + 1 := by
  unfold eno
  split_ifs with h
  · have := tri_mono hj
    omega
  · have := tri_mono hi
    omega

lemma colOf_eno (r m i j : ℕ) : colOf r m i j = digit r m (eno i j) := by
  unfold colOf eno
  split_ifs <;> rfl

lemma patt_congr' {r : ℕ} {x y : ℕ → ℕ → ℕ} {P : ℕ → Prop} (h : ∀ i j, P i → P j → x i j = y i j) {u : ℕ}
    (hu : P u) {l : List ℕ} (hl : ∀ z ∈ l, P z) : patt r x l u = patt r y l u :=
  patt_congr fun z hz => h z u (hl z hz) hu

lemma root_congr' {r : ℕ} {x y : ℕ → ℕ → ℕ} {P : ℕ → Prop} (h : ∀ i j, P i → P j → x i j = y i j) :
    ∀ {l : List ℕ}, (∀ z ∈ l, P z) → root r x l = root r y l
  | [], _ => rfl
  | z :: l, hl => by
    have h1 : ∀ a ∈ l, P a := fun a ha => hl a (List.mem_cons_of_mem _ ha)
    simp only [root]
    rw [root_congr' h h1, patt_congr' h (hl z List.mem_cons_self) h1]

lemma idx_congr {r b : ℕ} {x y : ℕ → ℕ → ℕ} {P : ℕ → Prop} (h : ∀ i j, P i → P j → x i j = y i j)
    {l : List ℕ} (hl : ∀ z ∈ l, P z) : idx r b x l = idx r b y l := by
  match l with
  | [] => rfl
  | [_] => rfl
  | w :: u :: z =>
    have hz : ∀ a ∈ z, P a := fun a ha => hl a (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha))
    simp only [idx]
    rw [patt_congr' h (hl u (List.mem_cons_of_mem _ List.mem_cons_self)) hz,
      patt_congr' h (hl w List.mem_cons_self) hz, root_congr' h hz]

lemma lists_lt {N : ℕ} : ∀ {n : ℕ} {l : List ℕ}, l ∈ lists N n → ∀ a ∈ l, a < N
  | 0, l, h, a, ha => by
    rw [lists, List.mem_singleton] at h
    rw [h] at ha
    exact absurd ha List.not_mem_nil
  | n + 1, l, h, a, ha => by
    obtain ⟨l', h1, h2⟩ := List.mem_flatMap.1 h
    obtain ⟨u, h3, rfl⟩ := List.mem_map.1 h2
    rcases List.mem_cons.1 ha with rfl | ha
    · exact List.mem_range.1 (List.mem_filter.1 h3).1
    · exact lists_lt h1 a ha

lemma length_lists_mem {N : ℕ} : ∀ {n : ℕ} {l : List ℕ}, l ∈ lists N n → l.length = n
  | 0, l, h => by
    rw [lists, List.mem_singleton] at h
    rw [h]
    rfl
  | n + 1, l, h => by
    obtain ⟨l', h1, h2⟩ := List.mem_flatMap.1 h
    obtain ⟨u, _, rfl⟩ := List.mem_map.1 h2
    rw [List.length_cons, length_lists_mem h1]

lemma below_filter (N : ℕ) (P : ℕ → Bool) (h : ℕ → ℕ) :
    below (fun u => if P u then 0 else h u) N = (((List.range N).filter fun u => !P u).map h).sum := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [below_succ, ih, List.range_succ, List.filter_append, List.map_append, List.sum_append]
    refine congrArg _ ?_
    cases hP : P N <;> simp [hP]

lemma sum_flatMap' (g : List ℕ → List ℕ) : ∀ L : List (List ℕ),
    (L.flatMap g).sum = (L.map fun l => (g l).sum).sum
  | [] => rfl
  | l :: L => by simp [sum_flatMap' g L]

lemma run_eq (N : ℕ) : ∀ (n : ℕ) (f : List ℕ → ℕ), run N n f = ((lists N n).map f).sum
  | 0, f => by simp [run, lists]
  | n + 1, f => by
    rw [run, run_eq N n, lists, List.map_flatMap, sum_flatMap']
    refine congrArg _ (List.map_congr_left fun l _ => ?_)
    rw [below_filter N (fun u => l.contains u) fun u => f (u :: l), List.map_map]
    rfl

lemma idx_eq {b : ℕ} {l : List ℕ} (h : l.length = b + 2) :
    ∃ w u z, l = w :: u :: z ∧ z.length = b := by
  match l, h with
  | w :: u :: z, h => exact ⟨w, u, z, rfl, by simpa using h⟩

lemma idx_lt {r b : ℕ} {x : ℕ → ℕ → ℕ} (hx : ∀ i j, x i j < r) {l : List ℕ} (h : l.length = b + 2) :
    idx r b x l < r ^ b * r ^ b * r ^ tri b := by
  obtain ⟨w, u, z, rfl, hz⟩ := idx_eq h
  have h1 := patt_lt hx u z
  have h2 := patt_lt hx w z
  have h3 := root_lt hx z
  rw [hz] at h1 h2 h3
  simp only [idx]
  have h4 : patt r x z u + r ^ b * patt r x z w < r ^ b * r ^ b := by
    calc _ < r ^ b * (patt r x z w + 1) := by rw [mul_add, mul_one]; omega
      _ ≤ _ := Nat.mul_le_mul_left _ h2
  calc _ < r ^ b * r ^ b * (root r x z + 1) := by rw [mul_add (r ^ b * r ^ b), mul_one]; omega
    _ ≤ _ := Nat.mul_le_mul_left _ h3

end LeapsInBounds.Proofs.RamseyPoints
