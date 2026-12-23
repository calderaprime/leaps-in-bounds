module

public import LeapsInBounds.Proofs.BookRamseyRow4.Row4Pages

@[expose] public section

/-!
# The row `m = 4`: the Heawood mask bound

Label the Heawood graph by the double tree of an edge `xy`: `x, y`, the other neighbours
`a₁, a₂` of `x` and `b₁, b₂` of `y`, the leaves `l₁₁, l₁₂` of `a₁`, `l₂₁, l₂₂` of `a₂`, `m₁₁, m₁₂` of `b₁`,
`m₂₁, m₂₂` of `b₂`, and the cross edges `l₁₁m₁₁, l₁₁m₂₁, l₁₂m₁₂, l₁₂m₂₂, l₂₁m₁₁, l₂₁m₂₂, l₂₂m₁₂, l₂₂m₂₁` (the canonical
labelling). For a set `M` of `t ≤ 7` of its vertices, let `J(M) = ∑_v C(m_v, 2)`, where `m_v` counts the neighbours
of `v` with the same membership in `M` as `v`. Then `2 J(M) ≥ 3 (7 - t)` (`heawood_masks`).

`hwChk` checks this for the mask with bits `m`, in closed natural-number arithmetic; `hwAll` checks all `2^14`
masks by eight kernel evaluations (`hwRange_ok0` … `hwRange_ok7`).
-/

namespace LeapsInBounds.Proofs.BookRamseyRow4

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {N : ℕ} {A : Fin N → Fin N → ℤ} {b : ℤ}

/-- `1` if the bits `a, p` agree. -/
def hwSame (a p : ℕ) : ℕ := 1 - (a + p) % 2

/-- The number of the three neighbours `p, q, r` whose bit agrees with `a`. -/
def hwS (a p q r : ℕ) : ℕ := hwSame a p + hwSame a q + hwSame a r

/-- `2 J(M)` for the canonical Heawood labelling, from the bits `n₀ … n₁₃`. -/
def hwF (n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 : ℕ) : ℕ :=
    hwS n0 n1 n2 n3 * (hwS n0 n1 n2 n3 - 1) +
    hwS n1 n0 n4 n5 * (hwS n1 n0 n4 n5 - 1) +
    hwS n2 n0 n6 n7 * (hwS n2 n0 n6 n7 - 1) +
    hwS n3 n0 n8 n9 * (hwS n3 n0 n8 n9 - 1) +
    hwS n4 n1 n10 n11 * (hwS n4 n1 n10 n11 - 1) +
    hwS n5 n1 n12 n13 * (hwS n5 n1 n12 n13 - 1) +
    hwS n6 n2 n10 n12 * (hwS n6 n2 n10 n12 - 1) +
    hwS n7 n2 n11 n13 * (hwS n7 n2 n11 n13 - 1) +
    hwS n8 n3 n10 n13 * (hwS n8 n3 n10 n13 - 1) +
    hwS n9 n3 n11 n12 * (hwS n9 n3 n11 n12 - 1) +
    hwS n10 n4 n6 n8 * (hwS n10 n4 n6 n8 - 1) +
    hwS n11 n4 n7 n9 * (hwS n11 n4 n7 n9 - 1) +
    hwS n12 n5 n6 n9 * (hwS n12 n5 n6 n9 - 1) +
    hwS n13 n5 n7 n8 * (hwS n13 n5 n7 n8 - 1)

/-- The mask bound for the mask with bits `m`. -/
def hwChk (m : ℕ) : Bool :=
  let n0 := m / 1 % 2
  let n1 := m / 2 % 2
  let n2 := m / 4 % 2
  let n3 := m / 8 % 2
  let n4 := m / 16 % 2
  let n5 := m / 32 % 2
  let n6 := m / 64 % 2
  let n7 := m / 128 % 2
  let n8 := m / 256 % 2
  let n9 := m / 512 % 2
  let n10 := m / 1024 % 2
  let n11 := m / 2048 % 2
  let n12 := m / 4096 % 2
  let n13 := m / 8192 % 2
  Nat.blt 7 (n0 + n1 + n2 + n3 + n4 + n5 + n6 + n7 + n8 + n9 + n10 + n11 + n12 + n13) || Nat.ble (3 * (7 - (n0 + n1 + n2 + n3 + n4 + n5 + n6 + n7 + n8 + n9 + n10 + n11 + n12 + n13))) (hwF n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13)

/-- `hwChk` for the masks `s, s + 1, …, s + n - 1`. -/
def hwRange (s n : ℕ) : Bool := Nat.rec (motive := fun _ => Bool) true (fun k acc => hwChk (s + k) && acc) n

theorem hwRange_spec (s : ℕ) : ∀ n, hwRange s n = true → ∀ k < n, hwChk (s + k) = true := by
  intro n
  induction n with
  | zero => intro _ k hk; omega
  | succ n ih =>
    intro hl k hk
    have e : hwRange s (n + 1) = (hwChk (s + n) && hwRange s n) := rfl
    rw [e, Bool.and_eq_true] at hl
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with l | l
    · exact ih hl.2 k l
    · rw [l]; exact hl.1

-- all `2^14` masks, in eight kernel evaluations of `2048` masks each (to keep the memory of one check low)
theorem hwRange_ok0 : hwRange 0 2048 = true := by decide +kernel
theorem hwRange_ok1 : hwRange 2048 2048 = true := by decide +kernel
theorem hwRange_ok2 : hwRange 4096 2048 = true := by decide +kernel
theorem hwRange_ok3 : hwRange 6144 2048 = true := by decide +kernel
theorem hwRange_ok4 : hwRange 8192 2048 = true := by decide +kernel
theorem hwRange_ok5 : hwRange 10240 2048 = true := by decide +kernel
theorem hwRange_ok6 : hwRange 12288 2048 = true := by decide +kernel
theorem hwRange_ok7 : hwRange 14336 2048 = true := by decide +kernel

theorem hwAll (m : ℕ) (hm : m < 16384) : hwChk m = true := by
  have e : m = 2048 * (m / 2048) + m % 2048 := (Nat.div_add_mod m 2048).symm
  have r : m % 2048 < 2048 := Nat.mod_lt _ (by norm_num)
  have q : m / 2048 < 8 := by omega
  interval_cases hq : m / 2048 <;> rw [e]
  · exact hwRange_spec 0 2048 hwRange_ok0 _ r
  · exact hwRange_spec 2048 2048 hwRange_ok1 _ r
  · exact hwRange_spec 4096 2048 hwRange_ok2 _ r
  · exact hwRange_spec 6144 2048 hwRange_ok3 _ r
  · exact hwRange_spec 8192 2048 hwRange_ok4 _ r
  · exact hwRange_spec 10240 2048 hwRange_ok5 _ r
  · exact hwRange_spec 12288 2048 hwRange_ok6 _ r
  · exact hwRange_spec 14336 2048 hwRange_ok7 _ r

/-- The three pair terms of one vertex, for bits `a, p, q, r ∈ {0, 1}`: twice their sum is `s (s - 1)`. -/
theorem hw_vertex (a p q r : ℕ) (ha : a = 0 ∨ a = 1) (hp : p = 0 ∨ p = 1) (hq : q = 0 ∨ q = 1)
    (hr : r = 0 ∨ r = 1) :
    2 * (((a : ℤ) * p * q + (1 - a) * (1 - p) * (1 - q)) + ((a : ℤ) * p * r + (1 - a) * (1 - p) * (1 - r)) +
      ((a : ℤ) * q * r + (1 - a) * (1 - q) * (1 - r))) = ((hwS a p q r * (hwS a p q r - 1) : ℕ) : ℤ) := by
  rcases ha with rfl | rfl <;> rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;>
    simp [hwS, hwSame]

/-- The Heawood mask bound for the canonical labelling `x, y, a1, a2, b1, b2, l11, l12, l21, l22, m11, m12, m21, m22`: for every
vertex `w` whose mask `M_w` meets these vertices in at most `7`, `3 (7 - t) ≤ 2 J(M_w)`. -/
theorem heawood_masks (h : Avoiding 3 b A) (x y a1 a2 b1 b2 l11 l12 l21 l22 m11 m12 m21 m22 w : Fin N)
    (ht : A x w + A y w + A a1 w + A a2 w + A b1 w + A b2 w + A l11 w + A l12 w + A l21 w + A l22 w + A m11 w + A m12 w + A m21 w + A m22 w ≤ 7) :
    3 * (7 - (A x w + A y w + A a1 w + A a2 w + A b1 w + A b2 w + A l11 w + A l12 w + A l21 w + A l22 w + A m11 w + A m12 w + A m21 w + A m22 w)) ≤
      2 * (pairT A x y a1 w + pairT A x y a2 w + pairT A x a1 a2 w) +
      2 * (pairT A y x b1 w + pairT A y x b2 w + pairT A y b1 b2 w) +
      2 * (pairT A a1 x l11 w + pairT A a1 x l12 w + pairT A a1 l11 l12 w) +
      2 * (pairT A a2 x l21 w + pairT A a2 x l22 w + pairT A a2 l21 l22 w) +
      2 * (pairT A b1 y m11 w + pairT A b1 y m12 w + pairT A b1 m11 m12 w) +
      2 * (pairT A b2 y m21 w + pairT A b2 y m22 w + pairT A b2 m21 m22 w) +
      2 * (pairT A l11 a1 m11 w + pairT A l11 a1 m21 w + pairT A l11 m11 m21 w) +
      2 * (pairT A l12 a1 m12 w + pairT A l12 a1 m22 w + pairT A l12 m12 m22 w) +
      2 * (pairT A l21 a2 m11 w + pairT A l21 a2 m22 w + pairT A l21 m11 m22 w) +
      2 * (pairT A l22 a2 m12 w + pairT A l22 a2 m21 w + pairT A l22 m12 m21 w) +
      2 * (pairT A m11 b1 l11 w + pairT A m11 b1 l21 w + pairT A m11 l11 l21 w) +
      2 * (pairT A m12 b1 l12 w + pairT A m12 b1 l22 w + pairT A m12 l12 l22 w) +
      2 * (pairT A m21 b2 l11 w + pairT A m21 b2 l22 w + pairT A m21 l11 l22 w) +
      2 * (pairT A m22 b2 l12 w + pairT A m22 b2 l21 w + pairT A m22 l12 l21 w) := by
  have c0 : A x w = ((A x w).toNat : ℤ) := (Int.toNat_of_nonneg (A_nonneg h x w)).symm
  have o0 : (A x w).toNat = 0 ∨ (A x w).toNat = 1 := by rcases h.binary x w with e | e <;> simp [e]
  have c1 : A y w = ((A y w).toNat : ℤ) := (Int.toNat_of_nonneg (A_nonneg h y w)).symm
  have o1 : (A y w).toNat = 0 ∨ (A y w).toNat = 1 := by rcases h.binary y w with e | e <;> simp [e]
  have c2 : A a1 w = ((A a1 w).toNat : ℤ) := (Int.toNat_of_nonneg (A_nonneg h a1 w)).symm
  have o2 : (A a1 w).toNat = 0 ∨ (A a1 w).toNat = 1 := by rcases h.binary a1 w with e | e <;> simp [e]
  have c3 : A a2 w = ((A a2 w).toNat : ℤ) := (Int.toNat_of_nonneg (A_nonneg h a2 w)).symm
  have o3 : (A a2 w).toNat = 0 ∨ (A a2 w).toNat = 1 := by rcases h.binary a2 w with e | e <;> simp [e]
  have c4 : A b1 w = ((A b1 w).toNat : ℤ) := (Int.toNat_of_nonneg (A_nonneg h b1 w)).symm
  have o4 : (A b1 w).toNat = 0 ∨ (A b1 w).toNat = 1 := by rcases h.binary b1 w with e | e <;> simp [e]
  have c5 : A b2 w = ((A b2 w).toNat : ℤ) := (Int.toNat_of_nonneg (A_nonneg h b2 w)).symm
  have o5 : (A b2 w).toNat = 0 ∨ (A b2 w).toNat = 1 := by rcases h.binary b2 w with e | e <;> simp [e]
  have c6 : A l11 w = ((A l11 w).toNat : ℤ) := (Int.toNat_of_nonneg (A_nonneg h l11 w)).symm
  have o6 : (A l11 w).toNat = 0 ∨ (A l11 w).toNat = 1 := by rcases h.binary l11 w with e | e <;> simp [e]
  have c7 : A l12 w = ((A l12 w).toNat : ℤ) := (Int.toNat_of_nonneg (A_nonneg h l12 w)).symm
  have o7 : (A l12 w).toNat = 0 ∨ (A l12 w).toNat = 1 := by rcases h.binary l12 w with e | e <;> simp [e]
  have c8 : A l21 w = ((A l21 w).toNat : ℤ) := (Int.toNat_of_nonneg (A_nonneg h l21 w)).symm
  have o8 : (A l21 w).toNat = 0 ∨ (A l21 w).toNat = 1 := by rcases h.binary l21 w with e | e <;> simp [e]
  have c9 : A l22 w = ((A l22 w).toNat : ℤ) := (Int.toNat_of_nonneg (A_nonneg h l22 w)).symm
  have o9 : (A l22 w).toNat = 0 ∨ (A l22 w).toNat = 1 := by rcases h.binary l22 w with e | e <;> simp [e]
  have c10 : A m11 w = ((A m11 w).toNat : ℤ) := (Int.toNat_of_nonneg (A_nonneg h m11 w)).symm
  have o10 : (A m11 w).toNat = 0 ∨ (A m11 w).toNat = 1 := by rcases h.binary m11 w with e | e <;> simp [e]
  have c11 : A m12 w = ((A m12 w).toNat : ℤ) := (Int.toNat_of_nonneg (A_nonneg h m12 w)).symm
  have o11 : (A m12 w).toNat = 0 ∨ (A m12 w).toNat = 1 := by rcases h.binary m12 w with e | e <;> simp [e]
  have c12 : A m21 w = ((A m21 w).toNat : ℤ) := (Int.toNat_of_nonneg (A_nonneg h m21 w)).symm
  have o12 : (A m21 w).toNat = 0 ∨ (A m21 w).toNat = 1 := by rcases h.binary m21 w with e | e <;> simp [e]
  have c13 : A m22 w = ((A m22 w).toNat : ℤ) := (Int.toNat_of_nonneg (A_nonneg h m22 w)).symm
  have o13 : (A m22 w).toNat = 0 ∨ (A m22 w).toNat = 1 := by rcases h.binary m22 w with e | e <;> simp [e]
  unfold pairT
  rw [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13] at ht ⊢
  clear c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13
  generalize (A x w).toNat = n0 at *
  generalize (A y w).toNat = n1 at *
  generalize (A a1 w).toNat = n2 at *
  generalize (A a2 w).toNat = n3 at *
  generalize (A b1 w).toNat = n4 at *
  generalize (A b2 w).toNat = n5 at *
  generalize (A l11 w).toNat = n6 at *
  generalize (A l12 w).toNat = n7 at *
  generalize (A l21 w).toNat = n8 at *
  generalize (A l22 w).toNat = n9 at *
  generalize (A m11 w).toNat = n10 at *
  generalize (A m12 w).toNat = n11 at *
  generalize (A m21 w).toNat = n12 at *
  generalize (A m22 w).toNat = n13 at *
  have p0 : n0 ≤ 1 := by rcases o0 with e | e <;> omega
  have p1 : n1 ≤ 1 := by rcases o1 with e | e <;> omega
  have p2 : n2 ≤ 1 := by rcases o2 with e | e <;> omega
  have p3 : n3 ≤ 1 := by rcases o3 with e | e <;> omega
  have p4 : n4 ≤ 1 := by rcases o4 with e | e <;> omega
  have p5 : n5 ≤ 1 := by rcases o5 with e | e <;> omega
  have p6 : n6 ≤ 1 := by rcases o6 with e | e <;> omega
  have p7 : n7 ≤ 1 := by rcases o7 with e | e <;> omega
  have p8 : n8 ≤ 1 := by rcases o8 with e | e <;> omega
  have p9 : n9 ≤ 1 := by rcases o9 with e | e <;> omega
  have p10 : n10 ≤ 1 := by rcases o10 with e | e <;> omega
  have p11 : n11 ≤ 1 := by rcases o11 with e | e <;> omega
  have p12 : n12 ≤ 1 := by rcases o12 with e | e <;> omega
  have p13 : n13 ≤ 1 := by rcases o13 with e | e <;> omega
  have hm : n0 * 1 + n1 * 2 + n2 * 4 + n3 * 8 + n4 * 16 + n5 * 32 + n6 * 64 + n7 * 128 + n8 * 256 + n9 * 512 + n10 * 1024 + n11 * 2048 + n12 * 4096 + n13 * 8192 < 16384 := by
    clear * - p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13
    omega
  have q0 : (n0 * 1 + n1 * 2 + n2 * 4 + n3 * 8 + n4 * 16 + n5 * 32 + n6 * 64 + n7 * 128 + n8 * 256 + n9 * 512 + n10 * 1024 + n11 * 2048 + n12 * 4096 + n13 * 8192) / 1 % 2 = n0 := by
    clear * - p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13
    omega
  have q1 : (n0 * 1 + n1 * 2 + n2 * 4 + n3 * 8 + n4 * 16 + n5 * 32 + n6 * 64 + n7 * 128 + n8 * 256 + n9 * 512 + n10 * 1024 + n11 * 2048 + n12 * 4096 + n13 * 8192) / 2 % 2 = n1 := by
    clear * - p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13
    omega
  have q2 : (n0 * 1 + n1 * 2 + n2 * 4 + n3 * 8 + n4 * 16 + n5 * 32 + n6 * 64 + n7 * 128 + n8 * 256 + n9 * 512 + n10 * 1024 + n11 * 2048 + n12 * 4096 + n13 * 8192) / 4 % 2 = n2 := by
    clear * - p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13
    omega
  have q3 : (n0 * 1 + n1 * 2 + n2 * 4 + n3 * 8 + n4 * 16 + n5 * 32 + n6 * 64 + n7 * 128 + n8 * 256 + n9 * 512 + n10 * 1024 + n11 * 2048 + n12 * 4096 + n13 * 8192) / 8 % 2 = n3 := by
    clear * - p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13
    omega
  have q4 : (n0 * 1 + n1 * 2 + n2 * 4 + n3 * 8 + n4 * 16 + n5 * 32 + n6 * 64 + n7 * 128 + n8 * 256 + n9 * 512 + n10 * 1024 + n11 * 2048 + n12 * 4096 + n13 * 8192) / 16 % 2 = n4 := by
    clear * - p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13
    omega
  have q5 : (n0 * 1 + n1 * 2 + n2 * 4 + n3 * 8 + n4 * 16 + n5 * 32 + n6 * 64 + n7 * 128 + n8 * 256 + n9 * 512 + n10 * 1024 + n11 * 2048 + n12 * 4096 + n13 * 8192) / 32 % 2 = n5 := by
    clear * - p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13
    omega
  have q6 : (n0 * 1 + n1 * 2 + n2 * 4 + n3 * 8 + n4 * 16 + n5 * 32 + n6 * 64 + n7 * 128 + n8 * 256 + n9 * 512 + n10 * 1024 + n11 * 2048 + n12 * 4096 + n13 * 8192) / 64 % 2 = n6 := by
    clear * - p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13
    omega
  have q7 : (n0 * 1 + n1 * 2 + n2 * 4 + n3 * 8 + n4 * 16 + n5 * 32 + n6 * 64 + n7 * 128 + n8 * 256 + n9 * 512 + n10 * 1024 + n11 * 2048 + n12 * 4096 + n13 * 8192) / 128 % 2 = n7 := by
    clear * - p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13
    omega
  have q8 : (n0 * 1 + n1 * 2 + n2 * 4 + n3 * 8 + n4 * 16 + n5 * 32 + n6 * 64 + n7 * 128 + n8 * 256 + n9 * 512 + n10 * 1024 + n11 * 2048 + n12 * 4096 + n13 * 8192) / 256 % 2 = n8 := by
    clear * - p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13
    omega
  have q9 : (n0 * 1 + n1 * 2 + n2 * 4 + n3 * 8 + n4 * 16 + n5 * 32 + n6 * 64 + n7 * 128 + n8 * 256 + n9 * 512 + n10 * 1024 + n11 * 2048 + n12 * 4096 + n13 * 8192) / 512 % 2 = n9 := by
    clear * - p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13
    omega
  have q10 : (n0 * 1 + n1 * 2 + n2 * 4 + n3 * 8 + n4 * 16 + n5 * 32 + n6 * 64 + n7 * 128 + n8 * 256 + n9 * 512 + n10 * 1024 + n11 * 2048 + n12 * 4096 + n13 * 8192) / 1024 % 2 = n10 := by
    clear * - p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13
    omega
  have q11 : (n0 * 1 + n1 * 2 + n2 * 4 + n3 * 8 + n4 * 16 + n5 * 32 + n6 * 64 + n7 * 128 + n8 * 256 + n9 * 512 + n10 * 1024 + n11 * 2048 + n12 * 4096 + n13 * 8192) / 2048 % 2 = n11 := by
    clear * - p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13
    omega
  have q12 : (n0 * 1 + n1 * 2 + n2 * 4 + n3 * 8 + n4 * 16 + n5 * 32 + n6 * 64 + n7 * 128 + n8 * 256 + n9 * 512 + n10 * 1024 + n11 * 2048 + n12 * 4096 + n13 * 8192) / 4096 % 2 = n12 := by
    clear * - p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13
    omega
  have q13 : (n0 * 1 + n1 * 2 + n2 * 4 + n3 * 8 + n4 * 16 + n5 * 32 + n6 * 64 + n7 * 128 + n8 * 256 + n9 * 512 + n10 * 1024 + n11 * 2048 + n12 * 4096 + n13 * 8192) / 8192 % 2 = n13 := by
    clear * - p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13
    omega
  have hc := hwAll _ hm
  unfold hwChk at hc
  simp only [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq] at hc
  rw [hw_vertex n0 n1 n2 n3 o0 o1 o2 o3]
  rw [hw_vertex n1 n0 n4 n5 o1 o0 o4 o5]
  rw [hw_vertex n2 n0 n6 n7 o2 o0 o6 o7]
  rw [hw_vertex n3 n0 n8 n9 o3 o0 o8 o9]
  rw [hw_vertex n4 n1 n10 n11 o4 o1 o10 o11]
  rw [hw_vertex n5 n1 n12 n13 o5 o1 o12 o13]
  rw [hw_vertex n6 n2 n10 n12 o6 o2 o10 o12]
  rw [hw_vertex n7 n2 n11 n13 o7 o2 o11 o13]
  rw [hw_vertex n8 n3 n10 n13 o8 o3 o10 o13]
  rw [hw_vertex n9 n3 n11 n12 o9 o3 o11 o12]
  rw [hw_vertex n10 n4 n6 n8 o10 o4 o6 o8]
  rw [hw_vertex n11 n4 n7 n9 o11 o4 o7 o9]
  rw [hw_vertex n12 n5 n6 n9 o12 o5 o6 o9]
  rw [hw_vertex n13 n5 n7 n8 o13 o5 o7 o8]
  have ht' : n0 + n1 + n2 + n3 + n4 + n5 + n6 + n7 + n8 + n9 + n10 + n11 + n12 + n13 ≤ 7 := by exact_mod_cast ht
  rcases hc with hc | hc
  · clear * - hc ht'
    omega
  · have e : ((3 * (7 - (n0 + n1 + n2 + n3 + n4 + n5 + n6 + n7 + n8 + n9 + n10 + n11 + n12 + n13)) : ℕ) : ℤ) = 3 * (7 - ((n0 : ℤ) + (n1 : ℤ) + (n2 : ℤ) + (n3 : ℤ) + (n4 : ℤ) + (n5 : ℤ) + (n6 : ℤ) + (n7 : ℤ) + (n8 : ℤ) + (n9 : ℤ) + (n10 : ℤ) + (n11 : ℤ) + (n12 : ℤ) + (n13 : ℤ))) := by
      rw [Nat.cast_mul, Nat.cast_sub ht']; push_cast; ring
    have := (Nat.cast_le (α := ℤ)).mpr hc
    unfold hwF at this
    simp only [Nat.cast_add] at this
    rw [e] at this
    linarith

end LeapsInBounds.Proofs.BookRamseyRow4
