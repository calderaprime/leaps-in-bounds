module

public import LeapsInBounds.Proofs.QaryCoveringSphere
import Mathlib.Tactic

/-!
# The excess (van Wee-type) lower bound for covering codes over any alphabet

Let `C` be a `q`-ary code of length `n` with covering radius `r ≥ 1`, `M = |C|`,
`N = n (q - 1)` the number of neighbours of a word, and `V_s = V_q(n, s)` the ball
volume. The excess on a word `y` is `δ(y) = |C ∩ B_r(y)| - 1 ≥ 0`; its total is
`M V_r - qⁿ`. A word `x` is *deep* if no codeword lies within distance `r - 1`
of it; there are at least `qⁿ - M V_{r-1}` deep words.

If a deep word `x` is covered once, by `c` at distance `r`, and `k` codewords lie
at distance `r + 1`, the neighbours of `x` are covered `r (q - 1) + (r + 1) k`
times in total, so they carry excess `r (q - 1) + (r + 1) k - N ≥ 0`, which is at
least the least non-negative residue `e` of `r (q - 1) - N` modulo `r + 1`. Each
unit of excess on a word is charged by at most `N - r - a` deep neighbours,
where the surplus `a` comes from the non-deep neighbours that every covered word
has. Double counting gives, for `e + a ≤ r` and the side conditions below,

  `e (qⁿ - M V_{r-1}) ≤ (N - r - a) (M V_r - qⁿ)`,

so `M ≥ qⁿ (N - r - a + e) / ((N - r - a) V_r + e V_{r-1})`. With `e = 0` it is
the sphere-covering bound; for `q = 2` and `a = 0` it is the bound of
G. J. M. van Wee, *Improved sphere bounds on the covering radius of codes*,
IEEE Trans. Inform. Theory 34 (1988), and for `r = 1` it reads
`K_q(n, 1) ≥ qⁿ / (n (q - 1))` when `(n - 1)(q - 1)` is odd.

This generalizes the module `TernaryCoveringVanWee` (by Deldor14; `q = 3`,
`r ≥ 2`) to every alphabet size and every radius `r ≥ 1`: the local inequality,
the neighbour-symmetry cancellation, the extra neighbour towards an outer centre
(`extra_neighbour`, `update_distance`) and the residue argument follow that
module, with the ternary shell intersection numbers replaced by a direct count
of the neighbours of a word inside a ball (`sh_hit`), valid for every `q`.
Written for the Leaps in Bounds registry by AI agents (Claude).
-/

@[expose] public section

namespace LeapsInBounds.Proofs.QaryCoveringExcess

open Finset LeapsInBounds.CoveringCode LeapsInBounds.Proofs.QaryCoveringSphere

variable {q n : ℕ}

/-- `1` if `x` is within distance `s` of `c`. -/
def hit (s : ℕ) (x c : Fin n → Fin q) : ℤ := if hammingDist x c ≤ s then 1 else 0

/-- The number of words of `C` within distance `s` of `x`. -/
def hits (C : Finset (Fin n → Fin q)) (s : ℕ) (x : Fin n → Fin q) : ℤ := ∑ c ∈ C, hit s x c

/-- `1` if some word of `C` is within distance `s` of `x`. -/
def near (C : Finset (Fin n → Fin q)) (s : ℕ) (x : Fin n → Fin q) : ℤ :=
  if ∃ c ∈ C, hammingDist x c ≤ s then 1 else 0

/-- Adjacency in the Hamming graph. -/
def adj (x y : Fin n → Fin q) : ℤ := if hammingDist x y = 1 then 1 else 0

/-- The sum of `f` over the neighbours of `x`. -/
def sh (f : (Fin n → Fin q) → ℤ) (x : Fin n → Fin q) : ℤ := ∑ y, adj x y * f y

/-- The number of neighbours of a word at distance `d` from `c` that lie within
distance `s` of `c`: `d` of them move closer to `c`, `d (q - 2)` stay at
distance `d` and `(n - d)(q - 1)` move away. -/
def cap (q n d s : ℕ) : ℕ :=
  (if d ≤ s + 1 then d else 0) + (if d ≤ s then d * (q - 2) else 0) +
    (if d + 1 ≤ s then (n - d) * (q - 1) else 0)

/-- Changing coordinate `i` of `x` to `v` changes the distance to `c` by the
change in agreement at `i` (from `TernaryCoveringVanWee`). -/
theorem update_distance (x c : Fin n → Fin q) (i : Fin n) (v : Fin q) :
    hammingDist (Function.update x i v) c + (if x i = c i then 0 else 1) =
      hammingDist x c + (if v = c i then 0 else 1) := by
  classical
  unfold hammingDist
  simp only [card_filter]
  let a := fun j => if Function.update x i v j ≠ c j then 1 else 0
  let b := fun j => if x j ≠ c j then 1 else 0
  have eq : ∑ j ∈ univ.erase i, a j = ∑ j ∈ univ.erase i, b j := by
    refine sum_congr rfl fun j hj => ?_
    have h := (mem_erase.mp hj).1
    simp [a, b, Function.update_of_ne h]
  have aa := sum_erase_add (s := univ) a (mem_univ i)
  have bb := sum_erase_add (s := univ) b (mem_univ i)
  change (∑ j, a j) + _ = (∑ j, b j) + _
  rw [← aa, ← bb, eq]
  simp [a, b, ne_eq]; split_ifs <;> omega

private theorem card_filter_ne (a : Fin q) :
    (univ.filter fun v : Fin q => v ≠ a).card = q - 1 := by
  rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin]

/-- The neighbours of `x` are the words `x` with one coordinate `i` changed to a
value `v ≠ x i`, each obtained once. -/
theorem sum_adj (x : Fin n → Fin q) (g : (Fin n → Fin q) → ℤ) :
    ∑ y, adj x y * g y =
      ∑ i, ∑ v ∈ univ.filter (fun v => v ≠ x i), g (Function.update x i v) := by
  have lhs : ∑ y, adj x y * g y = ∑ y ∈ univ.filter (fun y => hammingDist x y = 1), g y := by
    rw [sum_filter]
    refine sum_congr rfl fun y _ => ?_
    unfold adj
    split_ifs <;> simp
  have rhs : ∑ i, ∑ v ∈ univ.filter (fun v => v ≠ x i), g (Function.update x i v) =
      ∑ p ∈ (univ : Finset (Fin n × Fin q)).filter (fun p => p.2 ≠ x p.1),
        g (Function.update x p.1 p.2) := by
    rw [sum_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_filter]
  rw [lhs, rhs]
  symm
  apply Finset.sum_bij (fun p _ => Function.update x p.1 p.2)
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    have h := update_distance x x p.1 p.2
    simp only [hammingDist_self, ite_eq_right hp] at h
    rw [hammingDist_comm]
    simpa using h
  · intro p₁ hp₁ p₂ hp₂ h
    simp only [mem_filter, mem_univ, true_and] at hp₁ hp₂
    by_cases hi : p₁.1 = p₂.1
    · have h1 := congrFun h p₁.1
      rw [Function.update_self] at h1
      rw [hi, Function.update_self] at h1
      exact Prod.ext hi h1
    · exfalso
      have h1 := congrFun h p₁.1
      rw [Function.update_self, Function.update_of_ne hi] at h1
      exact hp₁ h1
  · intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy
    unfold hammingDist at hy
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hy
    have hiy : x i ≠ y i := by
      have : i ∈ univ.filter (fun j => x j ≠ y j) := by rw [hi]; exact mem_singleton_self i
      simpa using this
    refine ⟨(i, y i), by simpa using hiy.symm, ?_⟩
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · rw [Function.update_of_ne hj]
      by_contra hne
      have : j ∈ univ.filter (fun j => x j ≠ y j) := by simpa using hne
      rw [hi] at this
      exact hj (mem_singleton.mp this)
  · intro p _; rfl

private theorem hit_of_eq {s D : ℕ} {x c : Fin n → Fin q} (h : hammingDist x c = D) :
    hit s x c = ((if D ≤ s then 1 else 0 : ℕ) : ℤ) := by
  unfold hit; rw [h]; split_ifs <;> simp

/-- The neighbours of `x` within distance `s` of `c` number `cap q n d s`, where
`d` is the distance from `x` to `c`. -/
theorem sh_hit (s : ℕ) (x c : Fin n → Fin q) :
    sh (fun y => hit s y c) x = (cap q n (hammingDist x c) s : ℤ) := by
  unfold sh
  rw [sum_adj]
  set d := hammingDist x c with hd
  have key : ∀ i, ∑ v ∈ univ.filter (fun v => v ≠ x i), hit s (Function.update x i v) c =
      if x i = c i then (((q - 1) * (if d + 1 ≤ s then 1 else 0) : ℕ) : ℤ)
      else (((if d ≤ s + 1 then 1 else 0) + (q - 2) * (if d ≤ s then 1 else 0) : ℕ) : ℤ) := by
    intro i
    by_cases hxc : x i = c i
    · rw [ite_eq_left hxc]
      have hv : ∀ v ∈ univ.filter (fun v => v ≠ x i),
          hit s (Function.update x i v) c = ((if d + 1 ≤ s then 1 else 0 : ℕ) : ℤ) := by
        intro v hv
        have hv' : v ≠ x i := (mem_filter.mp hv).2
        have h := update_distance x c i v
        rw [ite_eq_left hxc, ite_eq_right (fun h' => hv' (h'.trans hxc.symm))] at h
        exact hit_of_eq (by omega)
      rw [sum_congr rfl hv, sum_const, card_filter_ne, nsmul_eq_mul]
      push_cast; ring
    · rw [ite_eq_right hxc]
      have hmem : c i ∈ univ.filter (fun v => v ≠ x i) := by
        simp only [mem_filter, mem_univ, true_and]; exact Ne.symm hxc
      rw [← add_sum_erase _ _ hmem]
      have h0 : hit s (Function.update x i (c i)) c = ((if d ≤ s + 1 then 1 else 0 : ℕ) : ℤ) := by
        have h := update_distance x c i (c i)
        rw [ite_eq_right hxc, ite_eq_left rfl] at h
        unfold hit
        split_ifs with h1 h2 h2 <;> omega
      have hv : ∀ v ∈ (univ.filter (fun v => v ≠ x i)).erase (c i),
          hit s (Function.update x i v) c = ((if d ≤ s then 1 else 0 : ℕ) : ℤ) := by
        intro v hv
        have hv1 : v ≠ c i := (mem_erase.mp hv).1
        have hv2 : v ≠ x i := (mem_filter.mp (mem_erase.mp hv).2).2
        have h := update_distance x c i v
        rw [ite_eq_right hxc, ite_eq_right hv1] at h
        exact hit_of_eq (by omega)
      rw [h0, sum_congr rfl hv, sum_const, card_erase_of_mem hmem, card_filter_ne, nsmul_eq_mul,
        show q - 1 - 1 = q - 2 by omega]
      push_cast; ring
  rw [sum_congr rfl fun i _ => key i]
  rw [← sum_filter_add_sum_filter_not univ (fun i => x i = c i)]
  rw [sum_congr rfl (fun i hi => ite_eq_left (mem_filter.mp hi).2),
    sum_congr rfl (fun i hi => ite_eq_right (mem_filter.mp hi).2), sum_const, sum_const,
    nsmul_eq_mul, nsmul_eq_mul]
  have hne : (univ.filter fun i => ¬ x i = c i).card = d := rfl
  have heq : (univ.filter fun i => x i = c i).card = n - d := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
      (fun i => x i = c i)
    simp only [card_univ, Fintype.card_fin] at this
    rw [hne] at this; omega
  rw [hne, heq]
  have hdn : d ≤ n := by
    simpa using hammingDist_le_card_fintype (x := x) (y := c)
  have hcap : (n - d) * ((q - 1) * (if d + 1 ≤ s then 1 else 0)) +
      d * ((if d ≤ s + 1 then 1 else 0) + (q - 2) * (if d ≤ s then 1 else 0)) = cap q n d s := by
    unfold cap
    split_ifs <;> ring
  exact_mod_cast hcap

theorem adj_nonneg (x y : Fin n → Fin q) : 0 ≤ adj x y := by
  unfold adj; split <;> norm_num

theorem sh_mono {f g : (Fin n → Fin q) → ℤ} (h : ∀ y, f y ≤ g y) (x : Fin n → Fin q) :
    sh f x ≤ sh g x :=
  sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h y) (adj_nonneg x y)

theorem sh_nonneg {f : (Fin n → Fin q) → ℤ} (h : ∀ y, 0 ≤ f y) (x : Fin n → Fin q) :
    0 ≤ sh f x :=
  sum_nonneg fun y _ => mul_nonneg (adj_nonneg x y) (h y)

theorem sh_lt {f g : (Fin n → Fin q) → ℤ} (h : ∀ y, f y ≤ g y) {x z : Fin n → Fin q}
    (hz : hammingDist x z = 1) (hlt : f z < g z) : sh f x < sh g x := by
  unfold sh
  apply sum_lt_sum (fun y _ => mul_le_mul_of_nonneg_left (h y) (adj_nonneg x y))
  exact ⟨z, mem_univ _, by simpa [adj, hz] using hlt⟩

theorem sh_add (f g : (Fin n → Fin q) → ℤ) (x : Fin n → Fin q) :
    sh (fun y => f y + g y) x = sh f x + sh g x := by
  unfold sh; simp only [mul_add, sum_add_distrib]

theorem sh_one (x : Fin n → Fin q) : sh (fun _ => (1 : ℤ)) x = (n : ℤ) * ((q - 1 : ℕ) : ℤ) := by
  unfold sh
  rw [sum_adj]
  have h (i : Fin n) : ∑ v ∈ univ.filter (fun v : Fin q => v ≠ x i), (1 : ℤ) = ((q - 1 : ℕ) : ℤ) := by
    rw [sum_const, card_filter_ne, nsmul_eq_mul, mul_one]
  simp only [h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem sh_sub (f g : (Fin n → Fin q) → ℤ) (x : Fin n → Fin q) :
    sh (fun y => f y - g y) x = sh f x - sh g x := by
  unfold sh; simp only [mul_sub, sum_sub_distrib]

theorem sum_mul_sh (f g : (Fin n → Fin q) → ℤ) :
    ∑ x, f x * sh g x = ∑ x, g x * sh f x := by
  unfold sh adj
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [hammingDist_comm y x]; ring

theorem sh_hits (C : Finset (Fin n → Fin q)) (s : ℕ) (x : Fin n → Fin q) :
    sh (hits C s) x = ∑ c ∈ C, (cap q n (hammingDist x c) s : ℤ) := by
  have h : sh (hits C s) x = ∑ c ∈ C, sh (fun y => hit s y c) x := by
    unfold sh hits
    simp_rw [mul_sum]
    rw [sum_comm]
  rw [h]
  exact sum_congr rfl fun c _ => sh_hit s x c

theorem sum_hits (C : Finset (Fin n → Fin q)) (s : ℕ) :
    ∑ x, hits C s x = (C.card : ℤ) * volume q n s := by
  unfold hits
  rw [sum_comm]
  have h (c : Fin n → Fin q) : ∑ x, hit s x c = (volume q n s : ℤ) := by
    have H := card_ball c s
    rw [ball, card_filter] at H
    unfold hit
    exact_mod_cast H
  simp [h]

private theorem hit_le_hits {C : Finset (Fin n → Fin q)} {s : ℕ} (x : Fin n → Fin q)
    {c : Fin n → Fin q} (hc : c ∈ C) : hit s x c ≤ hits C s x :=
  single_le_sum (f := hit s x) (fun i _ => by unfold hit; split <;> norm_num) hc

private theorem hits_mono {s t : ℕ} (C : Finset (Fin n → Fin q)) (x : Fin n → Fin q)
    (h : s ≤ t) : hits C s x ≤ hits C t x := by
  apply sum_le_sum; intro c _; unfold hit; split_ifs <;> omega

private theorem hits_cover {r : ℕ} {C : Finset (Fin n → Fin q)} (h : IsCovering r C)
    (x : Fin n → Fin q) : 1 ≤ hits C r x := by
  obtain ⟨c, hc, hd⟩ := h x
  simpa [hit, hd] using hit_le_hits (s := r) x hc

private theorem hit_le_near {C : Finset (Fin n → Fin q)} {s : ℕ} {c : Fin n → Fin q}
    (hc : c ∈ C) (z : Fin n → Fin q) : hit s z c ≤ near C s z := by
  unfold hit near
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd ⟨c, hc, h1⟩ h2
  · norm_num
  · exact le_rfl

/-- A centre on the outer sphere differs from `x` in more coordinates than a
centre on the preceding sphere; changing one of the extra coordinates towards the
outer centre gives a neighbour of `x` close to the outer centre and far from the
inner one (from `TernaryCoveringVanWee`). -/
theorem extra_neighbour {r : ℕ} (x c c' : Fin n → Fin q)
    (hc : hammingDist x c + 1 = r) (hd : hammingDist x c' = r) :
    ∃ z, hammingDist x z = 1 ∧ hammingDist z c' < r ∧ r ≤ hammingDist z c := by
  classical
  have ex : ∃ i, x i ≠ c' i ∧ x i = c i := by
    by_contra! h
    have sub : (univ.filter fun i => x i ≠ c' i) ⊆ (univ.filter fun i => x i ≠ c i) := by
      intro i hi; exact mem_filter.mpr ⟨mem_univ _, h i (mem_filter.mp hi).2⟩
    have H : hammingDist x c' ≤ hammingDist x c := card_le_card sub
    omega
  obtain ⟨i, xd, xc⟩ := ex
  refine ⟨Function.update x i (c' i), ?_, ?_, ?_⟩
  · have h := update_distance x x i (c' i)
    rw [ite_eq_left rfl, ite_eq_right (Ne.symm xd), hammingDist_self] at h
    rw [hammingDist_comm]; omega
  · have h := update_distance x c' i (c' i)
    rw [ite_eq_right xd, ite_eq_left rfl] at h
    omega
  · have h := update_distance x c i (c' i)
    have dc : c' i ≠ c i := fun h' => xd (xc.trans h'.symm)
    rw [ite_eq_left xc, ite_eq_right dc] at h
    omega

/-- The residue condition: a non-negative number `A + (r + 1) k - N` is at least
the residue of `A + r N` modulo `r + 1`. -/
private theorem gap_of_mod {A N r k e : ℕ} (he : e ≤ (A + r * N) % (r + 1))
    (hk : N ≤ A + (r + 1) * k) : e + N ≤ A + (r + 1) * k := by
  have e1 : (r + 1) * N = r * N + N := by ring
  have h1 : (A + (r + 1) * k - N) % (r + 1) = (A + r * N) % (r + 1) := by
    have : A + (r + 1) * k - N + (r + 1) * N = A + r * N + (r + 1) * k := by omega
    rw [← Nat.add_mul_mod_self_left (A + (r + 1) * k - N) (r + 1) N, this,
      Nat.add_mul_mod_self_left]
  have h2 := Nat.mod_le (A + (r + 1) * k - N) (r + 1)
  omega

private theorem cap_values {q n r : ℕ} (hq : 2 ≤ q) (hr : 1 ≤ r) :
    (cap q n r (r - 1) : ℤ) = r ∧
    (cap q n (r - 1) (r - 1) : ℤ) = ((r : ℤ) - 1) * ((q : ℤ) - 1) ∧
    (cap q n r r : ℤ) = (r : ℤ) * ((q : ℤ) - 1) ∧
    (cap q n (r + 1) r : ℤ) = (r : ℤ) + 1 ∧
    (∀ d, r + 2 ≤ d → cap q n d r = 0) ∧
    (∀ d, d + 1 ≤ r - 1 → d ≤ n → (cap q n d (r - 1) : ℤ) = (n : ℤ) * ((q : ℤ) - 1)) := by
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 2 := ⟨q - 2, by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, r = t + 1 := ⟨r - 1, by omega⟩
  simp only [cap, Nat.add_sub_cancel]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]; push_cast; ring
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]; push_cast; ring
  · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; push_cast; ring
  · intro d hd
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  · intro d hd hdn
    rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
    push_cast [Nat.cast_sub hdn]; ring

/-- The local inequality at a word `x`; summed over all words it gives the bound. -/
private theorem local_bound {r e a : ℕ} (hq : 2 ≤ q) (hr : 1 ≤ r)
    (hgap : e ≤ (r * (q - 1) + r * (n * (q - 1))) % (r + 1))
    (hA : e + a ≤ r) (hB : a + r ≤ (r - 1) * (q - 1) + 1)
    (hC : a + r ≤ (r - 1) * (q - 1) + e) (hD : a + r ≤ n * (q - 1))
    (C : Finset (Fin n → Fin q)) (cover : IsCovering r C) (x : Fin n → Fin q) :
    (e : ℤ) * (1 - hits C (r - 1) x) ≤
      (1 - near C (r - 1) x) * sh (fun y => hits C r y - 1) x +
        (sh (near C (r - 1)) x - r - a) * (hits C r x - 1) := by
  obtain ⟨cv1, cv2, cv3, cv4, cv5, cv6⟩ := cap_values (n := n) hq hr
  have hq1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
  have hr1 : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
  have hB' : (a : ℤ) + r ≤ ((r : ℤ) - 1) * ((q : ℤ) - 1) + 1 := by
    rw [← hr1, ← hq1]; exact_mod_cast hB
  have hC' : (a : ℤ) + r ≤ ((r : ℤ) - 1) * ((q : ℤ) - 1) + e := by
    rw [← hr1, ← hq1]; exact_mod_cast hC
  have hD' : (a : ℤ) + r ≤ (n : ℤ) * ((q : ℤ) - 1) := by
    rw [← hq1]; exact_mod_cast hD
  have hA' : (e : ℤ) + a ≤ r := by exact_mod_cast hA
  have hpos : ∀ y, 0 ≤ hits C r y - 1 := fun y => by have := hits_cover cover y; omega
  have he0 : (0 : ℤ) ≤ e := by positivity
  by_cases inside : ∃ c ∈ C, hammingDist x c ≤ r - 1
  · -- a word within distance `r - 1` of the code
    have ht : near C (r - 1) x = 1 := ite_eq_left inside
    rw [ht, sub_self, zero_mul, zero_add]
    obtain ⟨c, hc, hd⟩ := inside
    have h1 : 1 ≤ hits C (r - 1) x := by simpa [hit, hd] using hit_le_hits (s := r - 1) x hc
    have hlow : (cap q n (hammingDist x c) (r - 1) : ℤ) ≤ sh (near C (r - 1)) x := by
      rw [← sh_hit]; exact sh_mono (fun z => hit_le_near hc z) x
    have hdn : hammingDist x c ≤ n := by
      simpa using hammingDist_le_card_fintype (x := x) (y := c)
    have hx1 := hpos x
    by_cases closer : hammingDist x c + 1 ≤ r - 1
    · rw [cv6 _ closer hdn] at hlow
      linarith [mul_nonneg (show (0 : ℤ) ≤ sh (near C (r - 1)) x - r - a by linarith) hx1,
        mul_nonneg he0 (show (0 : ℤ) ≤ hits C (r - 1) x - 1 by linarith)]
    · have hdr : hammingDist x c = r - 1 := by omega
      rw [hdr, cv2] at hlow
      by_cases outer : ∃ c' ∈ C, hammingDist x c' = r
      · obtain ⟨c', hc', hd'⟩ := outer
        obtain ⟨z, hz, hzc', hzc⟩ := extra_neighbour x c c' (by omega) hd'
        have strict : sh (fun y => hit (r - 1) y c) x < sh (near C (r - 1)) x := by
          apply sh_lt (fun y => hit_le_near hc y) hz
          have e0 : hit (r - 1) z c = 0 := by unfold hit; rw [ite_eq_right (by omega)]
          have e1 : near C (r - 1) z = 1 := ite_eq_left ⟨c', hc', by omega⟩
          rw [e0, e1]; norm_num
        rw [sh_hit, hdr, cv2] at strict
        linarith [mul_nonneg (show (0 : ℤ) ≤ sh (near C (r - 1)) x - r - a by linarith) hx1,
          mul_nonneg he0 (show (0 : ℤ) ≤ hits C (r - 1) x - 1 by linarith)]
      · have same : hits C r x = hits C (r - 1) x := by
          apply sum_congr rfl; intro d hd
          have : hammingDist x d ≠ r := fun h => outer ⟨d, hd, h⟩
          unfold hit; split_ifs <;> omega
        rw [same]
        linarith [mul_nonneg (show (0 : ℤ) ≤ sh (near C (r - 1)) x - r - a + e by linarith)
          (show (0 : ℤ) ≤ hits C (r - 1) x - 1 by linarith)]
  · -- a deep word: no codeword within distance `r - 1`
    have ht : near C (r - 1) x = 0 := ite_eq_right inside
    have h0 : hits C (r - 1) x = 0 := by
      apply sum_eq_zero; intro c hc; unfold hit; exact ite_eq_right (fun h => inside ⟨c, hc, h⟩)
    rw [ht, h0]
    simp only [sub_zero, mul_one, one_mul]
    have far : ∀ c ∈ C, r ≤ hammingDist x c := fun c hc => by
      by_contra h; exact inside ⟨c, hc, by omega⟩
    have hdeg : sh (fun y => hits C r y - 1) x = sh (hits C r) x - (n : ℤ) * ((q : ℤ) - 1) := by
      rw [sh_sub, sh_one, hq1]
    by_cases z : hits C r x = 1
    · rw [z, sub_self, mul_zero, add_zero]
      have hc : ∀ c ∈ C, (cap q n (hammingDist x c) r : ℤ) =
          (r : ℤ) * ((q : ℤ) - 1) * hit r x c +
            ((r : ℤ) + 1) * ((if hammingDist x c = r + 1 then 1 else 0 : ℕ) : ℤ) := by
        intro c hc
        have := far c hc
        rcases (show hammingDist x c = r ∨ hammingDist x c = r + 1 ∨ r + 2 ≤ hammingDist x c by
          omega) with h | h | h
        · rw [h, cv3, hit_of_eq h, ite_eq_left le_rfl, ite_eq_right (by omega)]; push_cast; ring
        · rw [h, cv4, hit_of_eq h, ite_eq_right (by omega), ite_eq_left rfl]; push_cast; ring
        · rw [cv5 _ h, hit_of_eq rfl, ite_eq_right (by omega), ite_eq_right (by omega)]; push_cast; ring
      have hsum : sh (hits C r) x = (r : ℤ) * ((q : ℤ) - 1) * 1 +
          ((r : ℤ) + 1) * ((C.filter fun c => hammingDist x c = r + 1).card : ℤ) := by
        rw [sh_hits, sum_congr rfl hc, sum_add_distrib, ← mul_sum, ← mul_sum, card_filter]
        rw [show ∑ c ∈ C, hit r x c = hits C r x from rfl, z]
        push_cast; ring
      set k := (C.filter fun c => hammingDist x c = r + 1).card
      have nonneg : 0 ≤ sh (fun y => hits C r y - 1) x := sh_nonneg hpos x
      rw [hdeg, hsum] at nonneg ⊢
      have hk : n * (q - 1) ≤ r * (q - 1) + (r + 1) * k := by
        have : ((n * (q - 1) : ℕ) : ℤ) ≤ ((r * (q - 1) + (r + 1) * k : ℕ) : ℤ) := by
          push_cast; rw [hq1]; linarith
        exact_mod_cast this
      have g := gap_of_mod (A := r * (q - 1)) (N := n * (q - 1)) (r := r) (k := k) hgap hk
      have g' : ((e + n * (q - 1) : ℕ) : ℤ) ≤ ((r * (q - 1) + (r + 1) * k : ℕ) : ℤ) := by
        exact_mod_cast g
      push_cast at g'; rw [hq1] at g'
      linarith
    · have hδ : 1 ≤ hits C r x - 1 := by have := hits_cover cover x; omega
      have inward : (r : ℤ) * hits C r x ≤ sh (hits C (r - 1)) x := by
        rw [sh_hits]; unfold hits; rw [mul_sum]
        refine sum_le_sum fun c hc => ?_
        by_cases h : hammingDist x c ≤ r
        · have h' : hammingDist x c = r := le_antisymm h (far c hc)
          rw [h', cv1, hit_of_eq h', ite_eq_left le_rfl]; push_cast; ring_nf; exact le_rfl
        · rw [hit_of_eq rfl, ite_eq_right h]; push_cast; simp
      have inner : ∀ y, hits C (r - 1) y ≤ (hits C r y - 1) + near C (r - 1) y := by
        intro y
        unfold near; split
        · have := hits_mono C y (show r - 1 ≤ r by omega); omega
        · next no =>
          have zz : hits C (r - 1) y = 0 := by
            apply sum_eq_zero; intro c hc; unfold hit; exact ite_eq_right (fun hd => no ⟨c, hc, hd⟩)
          have := hits_cover cover y; omega
      have upper : sh (hits C (r - 1)) x ≤
          sh (fun y => hits C r y - 1) x + sh (near C (r - 1)) x := by
        rw [← sh_add]; exact sh_mono inner x
      obtain ⟨c, hc, hd⟩ := cover x
      have hcr : hammingDist x c = r := le_antisymm hd (far c hc)
      have tlow : (r : ℤ) ≤ sh (near C (r - 1)) x := by
        have := sh_mono (fun y => hit_le_near (s := r - 1) hc y) x
        rw [sh_hit, hcr, cv1] at this; exact this
      linarith [mul_nonneg (sub_nonneg.mpr tlow) (show (0 : ℤ) ≤ hits C r x - 1 - 1 by linarith),
        mul_nonneg (show (0 : ℤ) ≤ (r : ℤ) - a by linarith)
          (show (0 : ℤ) ≤ hits C r x - 1 - 1 by linarith), inward, upper, hA']

/-- Summing the local inequality: `e (qⁿ - M V_{r-1}) ≤ (N - r - a)(M V_r - qⁿ)`. -/
theorem excess_inequality {r e a : ℕ} (hq : 2 ≤ q) (hr : 1 ≤ r)
    (hgap : e ≤ (r * (q - 1) + r * (n * (q - 1))) % (r + 1))
    (hA : e + a ≤ r) (hB : a + r ≤ (r - 1) * (q - 1) + 1)
    (hC : a + r ≤ (r - 1) * (q - 1) + e) (hD : a + r ≤ n * (q - 1))
    (C : Finset (Fin n → Fin q)) (cover : IsCovering r C) :
    (e : ℤ) * ((q : ℤ) ^ n - C.card * volume q n (r - 1)) ≤
      ((n : ℤ) * ((q : ℤ) - 1) - r - a) * (C.card * volume q n r - (q : ℤ) ^ n) := by
  have hq1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
  have P := sum_le_sum (s := univ) (fun x _ => local_bound hq hr hgap hA hB hC hD C cover x)
  have size : ∑ _x : Fin n → Fin q, (1 : ℤ) = (q : ℤ) ^ n := by simp
  have lhs : ∑ x, (e : ℤ) * (1 - hits C (r - 1) x) =
      (e : ℤ) * ((q : ℤ) ^ n - C.card * volume q n (r - 1)) := by
    rw [← mul_sum, sum_sub_distrib, size, sum_hits]
  have rev := sum_mul_sh (fun x => 1 - near C (r - 1) x) (fun y => hits C r y - 1)
  have comp : ∀ y, sh (fun x => 1 - near C (r - 1) x) y =
      (n : ℤ) * ((q : ℤ) - 1) - sh (near C (r - 1)) y := by
    intro y; rw [sh_sub, sh_one, hq1]
  have rhs : ∑ x, ((1 - near C (r - 1) x) * sh (fun y => hits C r y - 1) x +
        (sh (near C (r - 1)) x - r - a) * (hits C r x - 1)) =
      ((n : ℤ) * ((q : ℤ) - 1) - r - a) * (C.card * volume q n r - (q : ℤ) ^ n) := by
    rw [sum_add_distrib, rev]
    simp_rw [comp]
    rw [← sum_add_distrib]
    have H : ∀ x, (hits C r x - 1) * ((n : ℤ) * ((q : ℤ) - 1) - sh (near C (r - 1)) x) +
        (sh (near C (r - 1)) x - r - a) * (hits C r x - 1) =
        ((n : ℤ) * ((q : ℤ) - 1) - r - a) * (hits C r x - 1) := fun x => by ring
    rw [sum_congr rfl fun x _ => H x, ← mul_sum, sum_sub_distrib, sum_hits, size]
  rw [lhs, rhs] at P
  exact P

/-- **The excess bound.** `K_q(n, r) ≥ m` whenever the residue `e`, the surplus
`a` and `m` satisfy these conditions on numbers. -/
theorem lowerBound_of_excess {r e a m : ℕ} (hq : 2 ≤ q) (hr : 1 ≤ r)
    (hgap : e ≤ (r * (q - 1) + r * (n * (q - 1))) % (r + 1))
    (hA : e + a ≤ r) (hB : a + r ≤ (r - 1) * (q - 1) + 1)
    (hC : a + r ≤ (r - 1) * (q - 1) + e) (hD : a + r ≤ n * (q - 1))
    (hround : (m - 1) * ((n * (q - 1) - r - a) * volume q n r + e * volume q n (r - 1)) <
      q ^ n * (n * (q - 1) - r - a + e)) :
    LowerBound q n r m := by
  intro C cover
  have T := excess_inequality hq hr hgap hA hB hC hD C cover
  have hq1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
  have hAi : ((n * (q - 1) - r - a : ℕ) : ℤ) = (n : ℤ) * ((q : ℤ) - 1) - r - a := by
    have h1 : ((n * (q - 1) - r - a : ℕ) : ℤ) = ((n * (q - 1) : ℕ) : ℤ) - r - a := by omega
    rw [h1]; push_cast; rw [hq1]
  set A := n * (q - 1) - r - a
  set X := A * volume q n r + e * volume q n (r - 1)
  have key : e * q ^ n + A * q ^ n ≤ C.card * X := by
    have : (e : ℤ) * (q : ℤ) ^ n + (A : ℤ) * (q : ℤ) ^ n ≤
        (C.card : ℤ) * ((A : ℤ) * volume q n r + e * volume q n (r - 1)) := by
      rw [hAi]; linarith [T]
    exact_mod_cast this
  by_contra hlt
  have h3 : C.card * X ≤ (m - 1) * X := Nat.mul_le_mul_right _ (by omega)
  have h4 : q ^ n * (A + e) = e * q ^ n + A * q ^ n := by ring
  omega

/-- The excess bound with every condition checked at once by `decide`, and the
volumes in the form `volumeFast` that the kernel evaluates quickly. -/
theorem lowerBound_of_excessFast {r e a m : ℕ}
    (h : 2 ≤ q ∧ 1 ≤ r ∧ e ≤ (r * (q - 1) + r * (n * (q - 1))) % (r + 1) ∧ e + a ≤ r ∧
      a + r ≤ (r - 1) * (q - 1) + 1 ∧ a + r ≤ (r - 1) * (q - 1) + e ∧ a + r ≤ n * (q - 1) ∧
      (m - 1) * ((n * (q - 1) - r - a) * volumeFast q n r + e * volumeFast q n (r - 1)) <
        q ^ n * (n * (q - 1) - r - a + e)) :
    LowerBound q n r m := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  rw [← volume_eq_volumeFast, ← volume_eq_volumeFast] at h8
  exact lowerBound_of_excess h1 h2 h3 h4 h5 h6 h7 h8

end LeapsInBounds.Proofs.QaryCoveringExcess
