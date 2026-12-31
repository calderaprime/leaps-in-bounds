import LeapsInBounds.Proofs.RamseyFiveTable

/-!
# Three colors: certificates found while the file is compiled

`dense% T i "..."` proves entry `i` of the table `T` from the entries before it. The text holds a rough
certificate: rows of small integers for the squares and a list of products with rough weights. All
totals must be negative; `Dense.steps` moves the integers until they are, with damped least squares
steps for the equations total = - s, all in whole numbers. The result is packed for `unpack` and
checked by the kernel. Nothing is proved about the search.
-/

namespace LeapsInBounds.Proofs.RamseyPoints

open LeapsInBounds.Proofs.RamseyCounting

/-- The checker on the certificate packed in `D` for entry `i` of `T`. -/
def okAt (T : List (ℕ × ℕ × ℕ × ℕ)) (i mask D : ℕ) : Bool :=
  check 3 3 120 threeUnits threeReps5 ![(T.getD i (0, 0, 0, 0)).1, (T.getD i (0, 0, 0, 0)).2.1,
      (T.getD i (0, 0, 0, 0)).2.2.1]
    (T.getD i (0, 0, 0, 0)).2.2.2 (U3 twoLow (T.take i)) mask (unpack 27 D)

lemma okAt.step {T : List (ℕ × ℕ × ℕ × ℕ)} {i mask D : ℕ} (c : okAt T i mask D = true)
    (h : ∀ e ∈ T.take i, Good3 e) : ∀ e ∈ T.take (i + 1), Good3 e :=
  take_step h (three_good (U3_good twoLow_good h) c)

namespace Dense

/-! ### Reading: one number, digits of varying base or with frequencies that adapt -/

abbrev R := StateM (ℕ × Array (Array ℕ))

/-- A digit in base `M`. -/
def uni (M : ℕ) : R ℕ := modifyGet fun (D, c) => (D % M, D / M, c)

/-- A decision that is `true` with odds `a` in `n`. -/
def odds (a n : ℕ) : R Bool := modifyGet fun (D, c) =>
  if D % n < a then (true, a * (D / n) + D % n, c) else (false, (n - a) * (D / n) + D % n - a, c)

/-- A symbol with the frequencies of context `x`; the first entry is what each use adds. -/
def sym (x : ℕ) : R ℕ := modifyGet fun (D, c) => Id.run do
  let a := c[x]!
  let T := a.foldl (· + ·) 0 - a[0]!
  let mut r := D % T
  let mut s := 1
  while a[s]! ≤ r do
    r := r - a[s]!
    s := s + 1
  return (s - 1, a[s]! * (D / T) + r, c.set! x (a.modify s (· + a[0]!)))

/-- The integers in the order 0, 1, -1, 2, -2, ... -/
def sgn (x : ℕ) : ℤ := if x % 2 = 1 then (x + 1) / 2 else -(x / 2)

/-- The frequencies at the start. -/
def freq : Array (Array ℕ) := (#[#[1, 13, 40, 37, 41, 56, 33, 18, 5, 1, 1, 2, 4, 3],
  #[2, 132, 36, 57, 9, 9, 2, 4], #[16, 131, 102, 8, 3, 2], #[32, 100, 81, 44, 16, 3],
  #[32, 12, 45, 6, 72, 4, 66, 2, 35, 1, 6]] : Array (Array ℕ)).map
    fun a => a ++ Array.replicate (25 - a.size) 1

/-! ### Symmetry -/

/-- Place `i` gets the color `c` of the digit at the place `s i`. -/
def mv (r : ℕ) (c s : List ℕ) (p : ℕ) : ℕ :=
  (List.range 3).foldl (fun a i => a + c.getD (digit r p (s.getD i 0)) 0 * r ^ i) 0

def rmv (c s : List ℕ) (ρ : ℕ) : ℕ :=
  c.getD (colOf 3 ρ (s.getD 0 0) (s.getD 1 0)) 0 + 3 * c.getD (colOf 3 ρ (s.getD 0 0) (s.getD 2 0)) 0 +
    9 * c.getD (colOf 3 ρ (s.getD 1 0) (s.getD 2 0)) 0

/-! ### Numbers side by side, 112 bits each, the first one highest -/

def two (e : ℕ) : ℤ := ((1 <<< e : ℕ) : ℤ)

def pk (a : Array ℤ) : ℤ := Id.run do
  let c := two 112
  let mut x := 0
  for i in [0:(a.size + 31) / 32] do
    let b := a.extract (32 * i) (32 * i + 32)
    x := x * two (112 * b.size) + b.foldl (fun x y => x * c + y) 0
  return x

/-- The last `n` of the numbers in `x`. -/
def unpk (n : ℕ) (x : ℤ) : Array ℤ := Id.run do
  let M := 1 <<< (112 * n)
  let y := ((x + (1 <<< 111 * ((M - 1) / (1 <<< 112 - 1)) : ℕ)) % (M : ℕ)).toNat
  let c := 1 <<< 112
  let h := two 111
  let mut out := Array.mkEmpty n
  for i in [0:(n + 31) / 32] do
    let mut z := (y >>> (3584 * i)) % 1 <<< 3584
    for _ in [0:min 32 (n - 32 * i)] do
      out := out.push (((z % c : ℕ) : ℤ) - h)
      z := z / c
  return out.reverse

/-! ### The search -/

/-- A square: the base, its patterns in classes with signs, the unit, the values on the classes. -/
structure Sq where
  ρ : ℕ
  O : Array (List (ℕ × ℤ))
  e : ℕ
  z : Array ℤ
  deriving Inhabited

/-- A product: its totals for weight 1, the unit, a root of the weight. -/
structure Pr where
  sl : Bool
  ρ : ℕ
  t : ℕ
  u : ℕ
  a : Array ℤ
  e : ℕ
  z : ℤ
  deriving Inhabited

/-- What the totals depend on: `n - 3`, a scale, the number of totals, and for each base the pairs of
patterns that occur: the total, the patterns, how often. There are `2 ^ cp` copies of each square, rounded
differently. During the search all values carry `cp + 6` more bits, and `M = 2 ^ (cp + 12)`. -/
structure Cell where
  m : ℤ
  M : ℤ
  G : ℕ
  H : Array (Array (ℕ × ℕ × ℕ × ℤ))
  N : Array ℤ
  deriving Inhabited

def Sq.y (s : Sq) : Array ℤ := Id.run do
  let mut y := Array.replicate 27 0
  for i in [0:s.O.size] do
    for (p, x) in s.O[i]! do y := y.set! p (x * s.z[i]!)
  return y

def Pr.v (c : Cell) (p : Pr) : ℤ :=
  let v := (p.z * p.z / c.M / if p.sl then c.m else 1).toNat
  let e := v.log2 - 30
  if c.M = 4096 then v >>> e <<< e else v

/-- The totals, scaled. -/
def total (c : Cell) (S : Array Sq) (P : Array Pr) : Array ℤ := Id.run do
  let mut T := Array.replicate c.G (0 : ℤ)
  for ρ in [0:27] do
    let Y := (S.filter (·.ρ = ρ)).map Sq.y
    if Y.size > 0 then
      let Q := (Array.range 729).map fun i => Y.foldl (fun a y => a + y[i / 27]! * y[i % 27]!) 0
      for (g, p, q, w) in c.H[ρ]! do
        T := T.modify g (· + w * (2 * (c.m - 1) * Q[27 * p + q]! + Q[28 * p]! + Q[28 * q]!))
  for p in P do
    let v := c.M * p.v c
    T := T.zipWith (fun x a => x + v * a) p.a
  return T

/-- The derivatives of all totals by all values, times the units, per pair of points; without zeros.
`fix`: the weights of `slack` products stay as they are. -/
def deriv (c : Cell) (fix : Bool) (S : Array Sq) (P : Array Pr) : Array (Array (ℕ × ℤ)) := Id.run do
  let nor := fun (e : ℕ) (m : ℤ) (d : Array ℤ) => Id.run do
    let e := two e
    let m := 2 * (c.m - 1) * m
    let mut l := Array.mkEmpty 200
    for g in [0:c.G] do
      let x := d[g]!
      if x ≠ 0 then l := l.push (g, x * e / (m * c.N[g]!))
    return l
  let mut out := #[]
  for s in S do
    let y := s.y
    let mut O := Array.replicate 27 (0, 0)
    for o in [0:s.O.size] do
      for (p, x) in s.O[o]! do O := O.set! p (o * c.G, 2 * x)
    let mut D := Array.replicate (s.O.size * c.G) (0 : ℤ)
    for (g, p, q, w) in c.H[s.ρ]! do
      let (a, b) := (y[p]!, y[q]!)
      let (o, x) := O[p]!
      if x ≠ 0 then D := D.modify (o + g) (· + x * w * ((c.m - 1) * b + a))
      let (o, x) := O[q]!
      if x ≠ 0 then D := D.modify (o + g) (· + x * w * ((c.m - 1) * a + b))
    for o in [0:s.O.size] do out := out.push (nor s.e 1 (D.extract (o * c.G) ((o + 1) * c.G)))
  for p in P do
    out := out.push (if fix && p.sl then #[] else nor p.e (if p.sl then c.m else 1) (p.a.map (2 * p.z * ·)))
  return out

/-- Steps with the same matrix: `J Jᵀ + μ` with `μ` its mean diagonal entry over `2 ^ k`. With `fix`, the
weights of `slack` products, coarse integers when `n` is large, only change while `k < 22`. -/
def steps (c : Cell) (fix : Bool) (s0 k n : ℕ) (S0 : Array Sq) (P0 : Array Pr) : Array Sq × Array Pr := Id.run do
  let G := c.G
  let J := deriv c (fix && 22 ≤ k) S0 P0
  let j := (J.foldl (fun (a : ℕ) d => d.foldl (fun a x => max a x.2.natAbs) a) 0).log2 - 26
  let J := J.map (·.map fun x => (x.1, x.2 / two j))
  -- row `i` of the matrix only matters from place `i` on, kept from place `i / 64 * 64` on
  let cut := fun (x : ℤ) => (Array.range (G / 64 + 1)).map fun b => x % two (112 * (G - 64 * b))
  let mut K := Array.replicate G (0 : ℤ)
  let mut tr : ℤ := 0
  for i in [0:J.size] do
    let x := cut (pk (J[i]!.foldl (fun a (g, d) => a.set! g d) (Array.replicate G 0)))
    for (g, d) in J[i]! do
      K := K.modify g (· + d * x[g / 64]!)
      tr := tr + d * d
  let f := two 40
  let μ := (tr / G / two k + 1) * f
  K := K.map (· * f)
  let mut V := #[]
  let mut U := #[]
  for i in [0:G] do
    let r := unpk (G - i) (K[i]! + μ * two (112 * (G - 1 - i)))
    let v := r[0]! / two 13
    V := V.push r[0]!
    let u := (r.map fun x => x * two 27 / v).set! 0 0
    let x := cut (pk u)
    U := U.push (u, pk u)
    for l in [i + 1:G] do
      let a := r[l - i]! / f
      K := K.modify l (· - a * x[l / 64]!)
  let mut S := S0
  let mut P := P0
  for _ in [0:n] do
    let mut W := pk <| (total c S P).zipWith (fun t n => (t / (2 * (c.m - 1) * n) + two s0) * f) c.N
    let mut w := #[]
    for i in [0:G] do
      let p := 112 * (G - 1 - i)
      let a := (2 * W + two p) / two (p + 1)
      w := w.push a
      W := W - a * two p - a / f * U[i]!.2
    let mut x := Array.replicate G (0 : ℤ)
    for i' in [0:G] do
      let i := G - 1 - i'
      let u := U[i]!.1
      let mut a := 0
      for l in [i + 1:G] do a := a + u[l - i]! * x[l]!
      x := x.set! i (w[i]! * f / V[i]! - a / f)
    let mut i := 0
    let Δ := fun (i e : ℕ) => -(J[i]!.foldl (fun a (g, d) => a + d * x[g]!) 0) * two e / two (40 + j)
    for l in [0:S.size] do
      let s := S[l]!
      let i0 := i
      S := S.set! l { s with z := (Array.range s.z.size).map fun o => s.z[o]! + Δ (i0 + o) s.e }
      i := i + s.z.size
    for l in [0:P.size] do
      let p := P[l]!
      P := P.set! l { p with z := p.z + Δ i p.e }
      i := i + 1
  return (S, P)

/-! ### From the text to the certificate -/

/-- Commuting symmetries of order 2 of the base `ρ`: colors and the map of the patterns. -/
def invs (Γ : List (List ℕ)) (ρ : ℕ) : List (List ℕ × List ℕ) := Id.run do
  let comp := fun (a b : List ℕ) => b.map (a.getD · 0)
  let mut E := []
  let mut gen := [List.range 27]
  for s in lists 3 3 do
    for c in Γ do
      let a := (List.range 27).map (mv 3 c s)
      if rmv c s ρ = ρ ∧ comp a a = List.range 27 ∧ a ∉ gen ∧ E.all fun b => comp a b.2 = comp b.2 a then
        E := E ++ [(c, a)]
        gen := gen ++ gen.map (comp a)
  return E

/-- The classes of the patterns in `K`, with signs, for the vectors with the signs `j` under `E`. -/
def classes (K : List ℕ) (E : List (List ℕ)) (j : ℕ) : Array (List (ℕ × ℤ)) := Id.run do
  let mut out := #[]
  let mut seen := []
  for p in K do
    if p ∉ seen then
      let mut l := [(p, (1 : ℤ))]
      let mut j := j
      for a in E do
        l := l ++ l.map fun (q, x) => (a.getD q 0, if j % 2 = 1 then -x else x)
        j := j / 2
      seen := seen ++ l.map (·.1)
      if (p, -1) ∉ l then out := out.push l.eraseDups
  return out

def mkCell (ks : List ℕ) (n : ℕ) (Γ : List (List ℕ)) (ρs : List ℕ) (w : ℕ → ℕ) : Cell := Id.run do
  let mut H := Array.replicate 27 #[]
  let mut N := #[]
  let mut keys := #[]
  for m in threeReps5 do
    if !forbidden 3 5 (fun c => ks.getD c 0) m then
      let mut hs := #[]
      for c in Γ do
        let V := comb 3 ((List.range 10).foldl (fun a e => a + c.getD (digit 3 m e) 0 * 3 ^ e) 0)
          threeUnits 0
        for j in [0:120] do
          let i := (V >>> (16 * j)) % 2 ^ 16
          if ρs.contains (i / 729) && i % 27 ≤ i / 27 % 27 then hs := hs.push i
      let key := hs.foldl (fun a i => a + (i + 7) ^ 5) 0
      if !keys.contains key then
        keys := keys.push key
        let mut t := 0
        for l in (hs.qsort (· < ·)).toList.splitBy (· == ·) do
          let i := l.headD 0
          let x := l.length * w (i / 729) * if i % 27 = i / 27 % 27 then 1 else 2
          H := H.modify (i / 729) (·.push (N.size, i % 27, i / 27 % 27, (x : ℤ)))
          t := t + x
        N := N.push (t : ℤ)
  return ⟨n - 3, 1, N.size, H, N⟩

/-- The totals of a product. -/
def prod (c : Cell) (k : Fin 3 → ℕ) (U : (Fin 3 → ℕ) → ℕ) (x : ℤ) (sl : Bool) (ρ t u : ℕ) : Array ℤ :=
  Id.run do
  let f := (Array.range 27).map fun p => (ind 3 3 t p : ℤ)
  let h := (Array.range 27).map fun p => (ind 3 3 u p : ℤ)
  let A : ℤ := cap 3 3 k U ρ t
  let C : ℤ := cap 3 3 k U ρ u
  let m := c.m
  let mut T := Array.replicate c.G 0
  for (g, p, q, w) in c.H[ρ]! do
    let (a, b, a', b') := (f[p]!, h[p]!, f[q]!, h[q]!)
    let y := if sl then 2 * A * C + m * (m - 1) * (a * b' + b * a') + m * (a * b + a' * b')
        - m * (A * (b + b') + C * (a + a'))
      else A * (b + b') - (m - 1) * (a * b' + b * a') - a * b - a' * b'
    T := T.modify g (· + x * w * y)
  return T

/-- The images of a term under the exchanges of colors: for each the base and the least form. -/
def images (Γ : List (List ℕ)) (ρ : ℕ) (f : List ℕ → List ℕ → ℕ) : List (ℕ × ℕ) :=
  Γ.map fun c =>
    let l := (lists 3 3).map fun s => (rmv c s ρ, f c s)
    l.foldl (fun a b => if b.1 < a.1 ∨ b.1 = a.1 ∧ b.2 < a.2 then b else a) (l.headD (0, 0))

/-- The rough certificate in the text, moved by all steps, with the images, packed for `unpack`. -/
def find (ks : List ℕ) (n : ℕ) (U : (Fin 3 → ℕ) → ℕ) : R (ℕ × ℕ) := do
  let Γ := (lists 3 3).filter fun c => (List.range 3).all fun x => ks.getD (c.getD x 0) 0 == ks.getD x 0
  let ρs := (List.range 27).filter fun ρ => Γ.all fun c => (lists 3 3).all fun s => ρ ≤ rmv c s ρ
  let E := (Array.range 27).map (invs Γ)
  let eg := fun ρ => if E[ρ]!.all (·.1 = [0, 1, 2]) then 1 else 2
  let c := mkCell ks n Γ ρs fun ρ => Γ.length / eg ρ
  let k0 ← uni 16
  let mut prog := #[]
  for _ in [0:← uni 16] do prog := prog.push (← uni 8)
  let s0 ← uni 64
  let cp ← uni 4
  let fix := (← uni 2) = 1
  let c := { c with M := 2 ^ (cp + 12) }
  let mut S := #[]
  let mut e1 : ℤ := 20
  for ρ in ρs do
    let K := (List.range 27).filter fun p => c.H[ρ]!.any fun x => x.2.1 = p ∨ x.2.2.1 = p
    for j in [0:2 ^ E[ρ]!.length] do
      let O := classes K (E[ρ]!.map (·.2)) j
      if O.size > 0 then
        let mut e := e1
        let mut dead := #[]
        for i in [0:← sym 0] do
          let x ← sym (if i = 0 then 1 else 2)
          e := if i = 0 then e + sgn x else e - x
          if i = 0 then e1 := e
          let mut z := #[]
          for o in [0:O.size] do
            let l ← if dead.contains o then pure 0 else sym 3
            let x ← uni (2 ^ (l - 1))
            z := z.push (if l = 0 then 0 else 2 ^ (l - 1) + x)
          let m := z.foldl max 0
          let q := (z.findIdx? (· = m)).getD 0
          dead := dead.push q
          let mut y : Array ℤ := #[]
          for o in [0:O.size] do
            let x := z[o]!
            y := y.push (if x ≠ 0 ∧ o ≠ q ∧ (← if x ≠ 0 ∧ o ≠ q then uni 2 else pure 0) = 1 then -x else x)
          S := S.push ⟨ρ, O, e.toNat + cp + 6, y.map (· * two (e.toNat + cp + 6))⟩
  let k : Fin 3 → ℕ := fun x => ks.getD x 0
  let mut Q := #[]
  for ρ in ρs do
    let ok := (Array.range 64).map (okT 3 3 k U ρ)
    let h := (Γ.flatMap fun c => (lists 3 3).filterMap fun s =>
      if rmv c s ρ = ρ then some ((Array.range 64).map (mv 4 (c ++ [3]) s)) else none)
    for t in [0:64] do
      if ok[t]! then
        for u in [0:64] do
          let a := 64 * t + u
          if h.all fun h => a ≤ 64 * h[t]! + h[u]! then
            Q := Q.push (false, ρ, t, u)
            if ok[u]! ∧ h.all fun h => a ≤ 64 * h[u]! + h[t]! then Q := Q.push (true, ρ, t, u)
  let mut P := #[]
  let mut n1 := Q.size
  let mut left ← uni 256
  let b ← uni 8
  for (sl, ρ, t, u) in Q do
    if left > 0 then
      if ← odds left n1 then
        left := left - 1
        let e := (e1 + sgn (← sym 4)).toNat + cp + 6
        let z : ℤ := 2 ^ b + (← uni (2 ^ b))
        P := P.push ⟨sl, ρ, t, u, prod c k U (eg ρ) sl ρ t u, e, z * two e⟩
      n1 := n1 - 1
  for i in [0:prog.size] do (S, P) := steps c fix (s0 + 2 * cp + 12) (min 28 (2 * k0 + 4 * i)) (prog[i]! + 1) S P
  -- the images and the packing
  let mut B : Array (Array ℕ × Array (ℕ × ℕ)) := Array.replicate 27 (#[], #[])
  for s in S.flatMap fun s => (Array.range (2 ^ cp)).map fun j =>
      { s with z := s.z.map fun x => (x + 64 * j + 32) / two (cp + 6) } do
    let y := s.y
    if y.any (· != 0) then
      let l := images Γ s.ρ fun c s =>
        let f := fun (x : ℤ) => (List.range 27).foldl (fun a p =>
          a + (x * y[p]! + off).toNat <<< (24 * mv 3 c s p)) 0
        min (f 1) (f (-1))
      for x in l.eraseDups do
        for _ in [0:l.count x / eg s.ρ] do B := B.modify x.1 fun b => (b.1.push x.2, b.2)
  for p in P do
    let v := (p.v c).toNat
    let l := images Γ p.ρ fun c s =>
      let t := mv 4 (c ++ [3]) s p.t
      let u := mv 4 (c ++ [3]) s p.u
      if p.sl then min (128 * t + u) (128 * u + t) else 128 * t + u
    if v > 0 then
      for x in l.eraseDups do
        B := B.modify x.1 fun b => (b.1, b.2.push ((if p.sl then 1 else 0) + 2 * (x.2 / 128 + 128 * (x.2 % 128)), v * l.count x))
  let used := (List.range 27).filter fun ρ => B[ρ]! != (#[], #[])
  let mut out := #[(used.length, 4), (31, 5)]
  for ρ in used do
    let (sq, pr) := B[ρ]!
    let K := (List.range 27).filter fun p => sq.any fun a => field a p != off
    out := out ++ #[(ρ, 6), (K.foldl (· + 2 ^ ·) 0, 27), (sq.size, 8)]
    for a in sq do
      let z := (K.map fun p => if field a p < off then 2 * (off - field a p) - 1 else 2 * (field a p - off))
      let z := (z.reverse.dropWhile (· = 0)).reverse
      let w := z.foldl (fun a x => max a (if x = 0 then 0 else x.log2 + 1)) 0
      out := out ++ #[(z.length, 5), (w, 5)] ++ (z.map (·, w)).toArray
    -- at most 31 bits of a weight fit
    let pr := pr.flatMap fun (x, v) =>
      let e := v.log2 - 30
      #[(x, v >>> e <<< e), (x, v % 2 ^ e)].filter (·.2 != 0)
    out := out.push (pr.size, 12)
    for (x, v) in pr do
      let e := v.log2 - 30
      out := out ++ #[(x, 15), (v >>> e, 31), (e, 6)]
  return (used.foldl (· + 2 ^ ·) 0, out.foldr (fun x a => x.1 + a <<< x.2) 0)

/-- The number written in base 91 with the characters from `#` to `~` without the backslash. -/
def b91 (s : String) : ℕ :=
  s.foldr (fun c a => if c = '\n' then a else a * 91 + (c.toNat - if c.toNat < 92 then 35 else 36)) 0

open Lean Elab Command

/-- The entries of a table, read from its definition. -/
def entries (T : Name) : MetaM (List (ℕ × ℕ × ℕ × ℕ)) := do
  let hd := fun (e : Expr) => (e.appFn!.appArg!.nat?).getD 0
  let mut l := []
  let mut e := mkConst T
  for _ in [0:1000] do
    e ← Meta.whnfD e
    if !e.isAppOfArity ``List.cons 3 then break
    let x := e.appFn!.appArg!
    let y := x.appArg!
    l := (hd x, hd y, hd y.appArg!, (y.appArg!.appArg!.nat?).getD 0) :: l
    e := e.appArg!
  return l.reverse

/-- `dense% T i "..."` proves `T.c<i>`: the check of entry `i` of the table `T`. -/
elab "dense% " x:ident i:num s:str : command => liftTermElabM do
  let T ← realizeGlobalConstNoOverloadWithInfo x
  let l ← entries T
  let i := i.getNat
  let (a, b, c, n) := l.getD i (0, 0, 0, 0)
  let (mask, D) := ((find [a, b, c] n (U3 twoLow (l.take i))).run' (b91 s.getString, freq)).run
  let ty := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool)
    (mkApp4 (mkConst ``okAt) (mkConst T) (mkRawNatLit i) (mkRawNatLit mask) (mkRawNatLit D)) (mkConst ``true)
  addDecl <| .thmDecl {
    name := T ++ Name.mkSimple s!"c{i}"
    levelParams := []
    type := ty
    value := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true) }

/-- `dense_table% T`: `T.to<i>` says that the entries before `i` hold, by the check `T.c<i>` where there
is one and by the recursion otherwise; then `T.upper_a_b_c` for all entries. -/
elab "dense_table% " x:ident : command => do
  let T ← liftCoreM (realizeGlobalConstNoOverloadWithInfo x)
  let l ← liftTermElabM (entries T)
  let id := fun (s : String) => mkIdent (rootNamespace ++ T ++ Name.mkSimple s)
  elabCommand (← `(theorem $(id "to0") : ∀ e ∈ List.take 0 $x, Good3 e := by simp))
  for i in [0:l.length] do
    let h := id s!"to{i}"
    let p ← if (← getEnv).contains (T ++ Name.mkSimple s!"c{i}") then `(okAt.step $(id s!"c{i}") $h)
      else `(take_step (i := $(quote i)) (d := (0, 0, 0, 0)) $h (recOk3_good twoLow_good $h (by decide +kernel)))
    elabCommand (← `(theorem $(id s!"to{i + 1}") : ∀ e ∈ List.take $(quote (i + 1)) $x, Good3 e := $p))
  for (a, b, c, n) in l do
    elabCommand (← `(theorem $(id s!"upper_{a}_{b}_{c}") :
      ThreeColorRamsey.UpperBound $(quote a) $(quote b) $(quote c) $(quote n) :=
      toUpper3 ($(id s!"to{l.length}") ($(quote a), $(quote b), $(quote c), $(quote n)) (by decide +kernel))))

end Dense

end LeapsInBounds.Proofs.RamseyPoints
