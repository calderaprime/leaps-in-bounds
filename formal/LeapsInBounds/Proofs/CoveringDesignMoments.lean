module

public import LeapsInBounds.Proofs.CoveringDesignCounts

/-!
# Charging ordered pairs of blocks

Split a budget W for a pair of distinct blocks among their common points.
At x, the sum of the intersection sizes minus one is the sum of q(q−1)
over all other points y, where q counts blocks on x and y. An affine
lower bound on each share, and an affine upper bound on q(q−1), give a
lower bound on the total received by x. The latter sum is even.
-/

@[expose] public section
namespace LeapsInBounds.Proofs.CoveringDesignMoments
open Finset LeapsInBounds.CoveringDesign CoveringDesignCounts
variable {v k t : ℕ} {B : Finset (Finset (Fin v))}

private def off (B : Finset (Finset (Fin v))) (f : Finset (Fin v) → Finset (Fin v) → ℕ) :=
  ∑ a ∈ B, ∑ b ∈ B.erase a, f a b

private theorem off_const (B : Finset (Finset (Fin v))) (c : ℕ) :
    off B (fun _ _ => c) = B.card * ((B.card - 1) * c) := by
  apply sum_const_nat
  intro a ha
  rw [sum_const, Nat.nsmul_eq_mul, card_erase_of_mem ha]

private theorem exchange (B : Finset (Finset (Fin v))) (S : Finset (Fin v))
    (f : Finset (Fin v) → Finset (Fin v) → ℕ) :
    ∑ x ∈ S, off (rows B x) f = off B (fun a b => (S ∩ (a ∩ b)).card * f a b) := by
  have rewrite (x : Fin v) : off (rows B x) f =
      off B (fun a b => if x ∈ a ∩ b then f a b else 0) := by
    unfold off rows
    rw [sum_filter]
    refine sum_congr rfl fun a _ => ?_
    by_cases hx : x ∈ a
    · rw [ite_eq_left hx, show (B.filter (x ∈ ·)).erase a = (B.erase a).filter (x ∈ ·) by
        ext; simp [and_assoc], sum_filter]
      simp [hx]
    · simp [hx]
  simp_rw [rewrite]
  unfold off
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [← sum_filter, sum_const, Nat.nsmul_eq_mul, filter_mem_eq_inter]

private def charge (w : ℕ) (B : Finset (Finset (Fin v))) (x : Fin v) :=
  off (rows B x) fun a b => w / (a ∩ b).card

private theorem budget (w : ℕ) (B : Finset (Finset (Fin v))) :
    ∑ x, charge w B x ≤ B.card * ((B.card - 1) * w) := by
  unfold charge
  rw [exchange, ← off_const]
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
  dsimp only
  rw [univ_inter, mul_comm]
  exact Nat.div_mul_le_self _ _

private theorem shared (B : Finset (Finset (Fin v))) (x : Fin v) :
    off (rows B x) (fun a b => (a ∩ b).card - 1) =
    ∑ y ∈ univ.erase x, mult B x y * (mult B x y - 1) := by
  have h := exchange (rows B x) (univ.erase x) (fun _ _ => 1)
  simp_rw [off_const, mul_one] at h
  refine Eq.trans ?_ h.symm
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
  dsimp only
  rw [show univ.erase x ∩ (a ∩ b) = (a ∩ b).erase x by ext; simp,
    card_erase_of_mem (mem_inter.mpr ⟨(mem_rows.mp ha).2,
      (mem_rows.mp (mem_erase.mp hb).2).2⟩)]

private theorem local_charge (hB : IsCovering v k t B) (x : Fin v) (w n m : ℕ)
    (line : ∀ s : Fin (k+1), 0 < s.val → n ≤ w / s.val + m * (s.val - 1)) :
    deg B x * ((deg B x - 1) * n) ≤ charge w B x +
      m * ∑ y ∈ univ.erase x, mult B x y * (mult B x y - 1) := by
  rw [← shared]
  unfold charge deg
  rw [← off_const]
  unfold off
  simp_rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun a ha => sum_le_sum fun b hb => ?_
  have cap := (card_le_card (inter_subset_left (s₁ := a) (s₂ := b))).trans_eq
    (hB.1 a (mem_rows.mp ha).1)
  exact line ⟨_, Nat.lt_succ_of_le cap⟩ (card_pos.mpr ⟨x, mem_inter.mpr
    ⟨(mem_rows.mp ha).2, (mem_rows.mp (mem_erase.mp hb).2).2⟩⟩)

private theorem even_pred (q : ℕ) : q * (q-1) = 2 * (q * (q-1) / 2) := by
  have h : (q * (q-1)) % 2 = 0 := by
    rw [Nat.mul_mod]
    rcases Nat.mod_two_eq_zero_or_one q with h|h
    · simp [h]
    · rw [show (q-1) % 2 = 0 by omega]; simp
  omega

/-- A point of degree d has pair counts q with sum d(k−1). Any affine
upper bound q(q−1) ≤ u q − l can therefore be summed exactly. -/
private theorem column (hB : IsCovering v k t B) {p : ℕ} (hp : Pairs B p)
    (x : Fin v) (u l : ℕ)
    (bound : ∀ q : Fin (deg B x+1), p ≤ q.val →
      q.val + (v-2)*p ≤ deg B x*(k-1) → q.val*(q.val-1) + l ≤ u*q.val) :
    ∑ y ∈ univ.erase x, mult B x y * (mult B x y - 1) ≤
      2 * ((u*(deg B x*(k-1)) - (v-1)*l) / 2) := by
  let f (y) := mult B x y * (mult B x y - 1)
  have hh (y) (hy : y ∈ univ.erase x) : f y + l ≤ u * mult B x y := by
    have h : mult B x y ≤ deg B x := card_le_card (filter_subset _ _)
    exact bound ⟨_,Nat.lt_succ_of_le h⟩ (hp x y (mem_erase.mp hy).1)
      (pair_max hB hp (mem_erase.mp hy).1)
  have h := sum_le_sum hh
  rw [sum_add_distrib, sum_const, Nat.nsmul_eq_mul, card_erase_of_mem (mem_univ _),
    card_univ, Fintype.card_fin, ← mul_sum, others hB] at h
  have ev : ∑ y ∈ univ.erase x, f y = 2 * ∑ y ∈ univ.erase x, f y / 2 := by
    rw [mul_sum]
    exact sum_congr rfl fun y _ => even_pred _
  change ∑ y ∈ univ.erase x, f y ≤ _
  omega

/-- A row of the numerical test holds the two affine bounds for one degree.
The entries are n,m for block intersections and u,l for point pairs. -/
structure Lines where
  n : ℕ
  m : ℕ
  u : ℕ
  l : ℕ

def Valid (v k p w a c d : ℕ) (f : Lines) : Prop :=
  (∀ s : Fin (k+1), 0 < s.val → f.n ≤ w / s.val + f.m * (s.val - 1)) ∧
  (∀ q : Fin (d+1), p ≤ q.val → q.val + (v-2)*p ≤ d*(k-1) →
    q.val*(q.val-1) + f.l ≤ f.u*q.val) ∧
  a + f.m * (2 * ((f.u*(d*(k-1)) - (v-1)*f.l) / 2)) ≤ d*((d-1)*f.n) + c*d

instance (v k p w a c d : ℕ) (f : Lines) : Decidable (Valid v k p w a c d f) := by
  unfold Valid
  infer_instance

/-- If every possible degree d pays at least a − cd, the ordered block
pairs must supply at least va − bkc. The numerical hypotheses use only
bounded quantification over integers. -/
theorem lower_of_lines {b r p : ℕ} (w a c : ℕ) (line : ℕ → Lines)
    (hp : ∀ B, IsCovering v k t B → Pairs B p)
    (start : (r-1)*(k-1) < (v-1)*p)
    (check : ∀ i : Fin (b+1), r ≤ i.val → i.val + (v-1)*r ≤ b*k →
      Valid v k p w a c i.val (line i.val))
    (test : b*((b-1)*w) + c*(b*k) < v*a) :
    LowerBound v k t (b+1) := by
  intro B hB
  by_contra! small
  have size : B.card ≤ b := by omega
  have low := point_min hB (hp B hB) start
  have cost (x : Fin v) (_ : x ∈ univ) : a ≤ charge w B x + c * deg B x := by
    have dx : deg B x ≤ b := (card_le_card (filter_subset _ _)).trans size
    obtain ⟨s,q,h⟩ := check ⟨_,Nat.lt_succ_of_le dx⟩ (low x)
      ((point_max hB low x).trans (Nat.mul_le_mul_right k size))
    let f := line (deg B x)
    have lo := local_charge hB x w f.n f.m s
    have hi := Nat.mul_le_mul_left f.m (column hB (hp B hB) x f.u f.l q)
    change a + f.m * (2 * ((f.u*(deg B x*(k-1)) - (v-1)*f.l) / 2)) ≤
      deg B x*((deg B x-1)*f.n) + c*deg B x at h
    omega
  have h := sum_le_sum cost
  rw [sum_add_distrib, ← mul_sum, total hB, sum_const, Nat.nsmul_eq_mul,
    card_univ, Fintype.card_fin] at h
  exact test.not_ge (h.trans (Nat.add_le_add
    ((budget w B).trans (Nat.mul_le_mul size (Nat.mul_le_mul_right w (by omega))))
    (Nat.mul_le_mul_left c (Nat.mul_le_mul_right k size))))

open CoveringDesignLift

theorem lower_9_4_2 : LowerBound 9 4 2 8 :=
  lower_of_lines (r := 3) (p := 1) 12 60 0
    (fun d => if d = 3 then ⟨12,6,2,2⟩ else ⟨8,2,4,4⟩)
    (fun _ h => pairs_two h) (by decide) (by decide) (by decide)

theorem lower_12_5_2 : LowerBound 12 5 2 9 :=
  lower_of_lines (r := 3) (p := 1) 60 360 20
    (fun d => if d = 3 then ⟨60,30,2,2⟩ else if d ≤ 5 then ⟨40,10,d,d⟩
      else ⟨12,0,d,d⟩)
    (fun _ h => pairs_two h) (by decide) (by decide) (by decide)

theorem lower_15_5_2 : LowerBound 15 5 2 13 :=
  lower_of_lines (r := 4) (p := 1) 12 108 0 (fun _ => ⟨12,6,3,3⟩)
    (fun _ h => pairs_two h) (by decide) (by decide) (by decide)

theorem lower_16_7_2 : LowerBound 16 7 2 8 :=
  lower_of_lines (r := 3) (p := 1) 12 32 0
    (fun d => if d = 3 then ⟨8,2,3,3⟩ else ⟨6,1,4,4⟩)
    (fun _ h => pairs_two h) (by decide) (by decide) (by decide)

theorem lower_13_6_3 : LowerBound 13 6 3 20 := pointDeletion lower_12_5_2
theorem lower_14_7_4 : LowerBound 14 7 4 40 := pointDeletion lower_13_6_3
theorem lower_15_8_5 : LowerBound 15 8 5 75 := pointDeletion lower_14_7_4
theorem lower_16_6_3 : LowerBound 16 6 3 35 := pointDeletion lower_15_5_2

end LeapsInBounds.Proofs.CoveringDesignMoments
