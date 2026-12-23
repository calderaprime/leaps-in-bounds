module

public import LeapsInBounds.Proofs.CageWindowSlow
public import LeapsInBounds.Proofs.CageWindowSplit
import Mathlib.Tactic

/-!
# Cage window certificates for a range of excesses

A certificate made for the excess `e₀` is a polynomial `C ≥ D w_s` on windows that hold every `x`
with `|G x| ≤ e₀`, so also every `x` with `|G x| ≤ e` for `e ≤ e₀`. In terms of `E_2(e) = G² - e`
the same polynomial has the coefficients of `cshift (e - e₀)` (`peval_cshift`). So the positivity
is tested once, and for each `e` only the ends of the windows and the bound are computed. With
`e = 0` this covers the Moore order.

* `no_excess_of_range`: a pair with opposite weights (`rangePos`, once), and for every `e` of a
  list `lo, lo + step, …` no integer between its two bounds (`rangeAll`).
* `no_excess_of_range_cuts`: a list of certificates (`cutPos` for each, once); for an excess `e`
  each gives the cut `∑ w_s n_s ≤ U(e) / D` (`cutAt`), and every point of the box breaks one
  (`cutsOne`). `no_excess_of_range_cuts_box`: the same with the box written out, so that a large
  box can be run through in several kernel checks (`noPoint_split`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace LeapsInBounds.Proofs.CageWindow

open SimpleGraph Finset LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.RegularWindow

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {d k e : ℕ}

/-- The coefficients, in terms of `E_j(e₀ + t)`, of a polynomial given in terms of `E_j(e₀)`. -/
def cshift (t : ℤ) (c : Cert) : Cert :=
  ⟨c.D, c.w, c.c.map fun r => [r.getD 0 0 + t * r.getD 2 0, r.getD 1 0 + 2 * t * r.getD 3 0,
    r.getD 2 0, r.getD 3 0], c.limit⟩

lemma cshift_co (t : ℤ) (c : Cert) (i : ℕ) :
    (cshift t c).co i 0 = c.co i 0 + t * c.co i 2 ∧
    (cshift t c).co i 1 = c.co i 1 + 2 * t * c.co i 3 ∧
    (cshift t c).co i 2 = c.co i 2 ∧ (cshift t c).co i 3 = c.co i 3 := by
  simp only [cshift, Cert.co, List.getD_eq_getElem?_getD, List.getElem?_map]
  rcases c.c[i]? with _ | r <;> simp

lemma peval_cshift (d k e₀ e : ℕ) (c : Cert) (x : ℝ) :
    peval (cpoly d k e (cshift ((e : ℤ) - e₀) c)) x = peval (cpoly d k e₀ c) x := by
  rw [peval_cpoly, peval_cpoly]
  have len : (cshift ((e : ℤ) - e₀) c).c.length = c.c.length := by simp [cshift]
  rw [len]
  refine sum_congr rfl fun i _ => ?_
  obtain ⟨h0, h1, h2, h3⟩ := cshift_co ((e : ℤ) - e₀) c i
  rw [h0, h1, h2, h3]
  push_cast
  ring

/-- The shifted certificate, with the same `lam` and `mu`. -/
def shiftC (t : ℤ) (c : CCert) : CCert := ⟨cshift t c.base, c.lam, c.mu⟩

/-- A certificate made for `e₀` and positive on the windows bounds the count for the excess `e`. -/
lemma shifted_le {e₀ : ℕ} {DW : ℤ} {win : List (ℤ × ℤ)} {N : ℕ → ℕ} (hW : 0 < DW)
    (hab : ∀ s < k, wa win s < wb win s)
    (H : ∀ c : CCert, shapeOK k c.base = true → capOK k c = true →
      (∀ s < k, ∀ x : ℝ, (wa win s : ℝ) / DW ≤ x → x ≤ (wb win s : ℝ) / DW →
        (c.base.D : ℝ) * c.base.wt s ≤ peval (cpoly d k e c.base) x) →
      c.base.D * ∑ s ∈ range k, c.base.wt s * (N s : ℤ) ≤ cageU d k e (Fintype.card V) c)
    (c : CCert) (hp : posAny d k e₀ DW win c.base = true)
    (hs : shapeOK k (shiftC ((e : ℤ) - e₀) c).base = true)
    (hk : capOK k (shiftC ((e : ℤ) - e₀) c) = true) :
    c.base.D * ∑ s ∈ range k, c.base.wt s * (N s : ℤ) ≤
      cageU d k e (Fintype.card V) (shiftC ((e : ℤ) - e₀) c) := by
  refine H (shiftC ((e : ℤ) - e₀) c) hs hk fun s hs' x ha hb => ?_
  show (c.base.D : ℝ) * c.base.wt s ≤ peval (cpoly d k e (cshift ((e : ℤ) - e₀) c.base)) x
  rw [peval_cshift]
  exact posAny_sound hp hW hs' (hab s hs') x ha hb

/-! ### Pairs -/

/-- The part of the check of a pair that does not depend on the excess: `C ≥ D w_s` on the
windows, for the polynomials in terms of `e₀`, and opposite weights. -/
def rangePos (d k e₀ : ℕ) (DW : ℤ) (win : List (ℤ × ℤ)) (c₁ c₂ : CCert) : Bool :=
  decide (0 < c₁.base.D) && decide (0 < c₂.base.D) && posAny d k e₀ DW win c₁.base &&
    posAny d k e₀ DW win c₂.base && allBelow (fun s => decide (c₂.base.wt s = -c₁.base.wt s)) k

/-- The part that depends on the excess `e`: the windows, the shapes and caps of the shifted
certificates, and no integer between the two bounds. -/
def rangeOne (d k e₀ e : ℕ) (DW : ℤ) (win : List (ℤ × ℤ)) (c₁ c₂ : CCert) : Bool :=
  winOK d k e DW win && shapeOK k (shiftC ((e : ℤ) - e₀) c₁).base &&
    capOK k (shiftC ((e : ℤ) - e₀) c₁) && shapeOK k (shiftC ((e : ℤ) - e₀) c₂).base &&
    capOK k (shiftC ((e : ℤ) - e₀) c₂) &&
    decide (cageU d k e ((moore d k : ℤ) + e) (shiftC ((e : ℤ) - e₀) c₂) <
      -(cageU d k e ((moore d k : ℤ) + e) (shiftC ((e : ℤ) - e₀) c₁) / c₁.base.D) * c₂.base.D)

/-- `rangeOne` for the excesses `lo`, `lo + step`, …, `lo + step (cnt - 1)`. -/
def rangeAll (d k e₀ lo step cnt : ℕ) (DW : ℤ) (win : List (ℤ × ℤ)) (c₁ c₂ : CCert) : Bool :=
  allBelow (fun j => rangeOne d k e₀ (lo + step * j) DW win c₁ c₂) cnt

/-- **Exclusion of a range of excesses by one pair of certificates.** -/
theorem no_excess_of_range {e₀ lo step cnt j : ℕ} (DW : ℤ) (win : List (ℤ × ℤ)) (c₁ c₂ : CCert)
    (hc : rangePos d k e₀ DW win c₁ c₂ = true)
    (hall : rangeAll d k e₀ lo step cnt DW win c₁ c₂ = true) (hj : j < cnt)
    (he : e = lo + step * j) : ¬ Excess G d k e := by
  intro h
  have hn : (moore d k : ℤ) + e = Fintype.card V := by have := h.card; omega
  unfold rangePos at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hD₁, hD₂⟩, hp₁⟩, hp₂⟩, hopp⟩ := hc
  have one := of_allBelow hall j hj
  rw [← he] at one
  unfold rangeOne at one
  rw [hn] at one
  simp only [Bool.and_eq_true, decide_eq_true_eq] at one
  obtain ⟨⟨⟨⟨⟨hw, hs₁⟩, hk₁⟩, hs₂⟩, hk₂⟩, hb⟩ := one
  obtain ⟨hW, W⟩ := windows_of_winOK hw
  obtain ⟨N, -, H⟩ := cage_sum h W
  have hW' : (0 : ℝ) < DW := by exact_mod_cast hW
  have hab : ∀ s < k, wa win s < wb win s := fun s hs => by
    have := (div_lt_div_iff_of_pos_right hW').mp (W.lt s hs)
    exact_mod_cast this
  have b1 := shifted_le hW hab H c₁ hp₁ hs₁ hk₁
  have b2 := shifted_le hW hab H c₂ hp₂ hs₂ hk₂
  have neg : ∑ s ∈ range k, c₂.base.wt s * (N s : ℤ) =
      -∑ s ∈ range k, c₁.base.wt s * (N s : ℤ) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun s hs => ?_
    rw [of_decide_eq_true (of_allBelow hopp s (mem_range.mp hs)), neg_mul]
  rw [neg] at b2
  have q1 : ∑ s ∈ range k, c₁.base.wt s * (N s : ℤ) ≤
      cageU d k e (Fintype.card V) (shiftC ((e : ℤ) - e₀) c₁) / c₁.base.D :=
    (Int.le_ediv_iff_mul_le hD₁).mpr (by rw [mul_comm]; exact b1)
  have q2 := lt_of_le_of_lt b2 hb
  have q3 : -∑ s ∈ range k, c₁.base.wt s * (N s : ℤ) <
      -(cageU d k e (Fintype.card V) (shiftC ((e : ℤ) - e₀) c₁) / c₁.base.D) := by
    by_contra hcon
    rw [not_lt] at hcon
    have := mul_le_mul_of_nonneg_left hcon hD₂.le
    linarith
  omega

/-! ### Several certificates and an enumeration -/

/-- The cut that the certificate `c`, made for `e₀`, gives for the excess `e` (`n` vertices):
its shifted coefficients, and the limit `U / D + 1`. -/
def cutAt (d k e₀ e : ℕ) (n : ℤ) (c : CCert) : Cert :=
  ⟨c.base.D, c.base.w, (cshift ((e : ℤ) - e₀) c.base).c,
    cageU d k e n (shiftC ((e : ℤ) - e₀) c) / c.base.D + 1⟩

/-- The part of the check of one certificate that does not depend on the excess. -/
def cutPos (d k e₀ : ℕ) (DW : ℤ) (win : List (ℤ × ℤ)) (c : CCert) : Bool :=
  decide (0 < c.base.D) && posAny d k e₀ DW win c.base

/-- The windows, and the shapes and caps of the shifted certificates. -/
def cutsShape (d k e₀ e : ℕ) (DW : ℤ) (win : List (ℤ × ℤ)) (cs : List CCert) : Bool :=
  winOK d k e DW win &&
    (cs.all fun c => shapeOK k (shiftC ((e : ℤ) - e₀) c).base &&
      capOK k (shiftC ((e : ℤ) - e₀) c) && (c.base.w.length == k))

/-- The part that depends on the excess `e`: `cutsShape`, and every point of the box that the cuts
give breaks one of them. -/
def cutsOne (d k e₀ e : ℕ) (DW : ℤ) (win : List (ℤ × ℤ)) (cs : List CCert) : Bool :=
  cutsShape d k e₀ e DW win cs &&
    noPoint ((cs.map (cutAt d k e₀ e ((moore d k : ℤ) + e))).map fun c => (c.w, c.limit))
      (boxOf (cs.map (cutAt d k e₀ e ((moore d k : ℤ) + e))) k ((moore d k : ℤ) + e))
      ((moore d k : ℤ) + e - 1) []

/-- `cutsShape`, and the box that the cuts give is `bx`. -/
def cutsBox (d k e₀ e : ℕ) (DW : ℤ) (win : List (ℤ × ℤ)) (cs : List CCert)
    (bx : List (ℤ × ℤ)) : Bool :=
  cutsShape d k e₀ e DW win cs &&
    decide (boxOf (cs.map (cutAt d k e₀ e ((moore d k : ℤ) + e))) k ((moore d k : ℤ) + e) = bx)

/-- **Exclusion of an excess by certificates made for a larger one, and an enumeration**; the box
is given, and its enumeration is a hypothesis (it can be split, `noPoint_split`). -/
theorem no_excess_of_range_cuts_box {e₀ : ℕ} (DW : ℤ) (win : List (ℤ × ℤ)) (cs : List CCert)
    (hc : ∀ c ∈ cs, cutPos d k e₀ DW win c = true) (bx : List (ℤ × ℤ))
    (h1 : cutsBox d k e₀ e DW win cs bx = true)
    (hno : noPoint ((cs.map (cutAt d k e₀ e ((moore d k : ℤ) + e))).map fun c => (c.w, c.limit))
      bx ((moore d k : ℤ) + e - 1) [] = true) : ¬ Excess G d k e := by
  intro h
  have hn : (moore d k : ℤ) + e = Fintype.card V := by have := h.card; omega
  unfold cutsBox cutsShape at h1
  rw [hn] at h1 hno
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  obtain ⟨⟨hw, hall⟩, hbx⟩ := h1
  rw [← hbx] at hno
  obtain ⟨hW, W⟩ := windows_of_winOK hw
  obtain ⟨N, total, H⟩ := cage_sum h W
  have hW' : (0 : ℝ) < DW := by exact_mod_cast hW
  have hab : ∀ s < k, wa win s < wb win s := fun s hs => by
    have := (div_lt_div_iff_of_pos_right hW').mp (W.lt s hs)
    exact_mod_cast this
  have each : ∀ cc ∈ cs, (shapeOK k (shiftC ((e : ℤ) - e₀) cc).base = true ∧
      capOK k (shiftC ((e : ℤ) - e₀) cc) = true) ∧ (cc.base.w.length == k) = true := by
    intro cc hcc
    have a2 := List.all_eq_true.mp hall cc hcc
    simpa only [Bool.and_eq_true] using a2
  refine cuts_exclude (cs.map (cutAt d k e₀ e (Fintype.card V))) N total ?_ ?_ hno
  · intro c hc'
    obtain ⟨cc, hcc, rfl⟩ := List.mem_map.mp hc'
    have a1 := hc cc hcc
    unfold cutPos at a1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at a1
    obtain ⟨⟨hs, hk⟩, -⟩ := each cc hcc
    have b := shifted_le hW hab H cc a1.2 hs hk
    have q : ∑ s ∈ range k, cc.base.wt s * (N s : ℤ) ≤
        cageU d k e (Fintype.card V) (shiftC ((e : ℤ) - e₀) cc) / cc.base.D :=
      (Int.le_ediv_iff_mul_le a1.1).mpr (by rw [mul_comm]; exact b)
    show ∑ s ∈ range k, cc.base.wt s * (N s : ℤ) <
      cageU d k e (Fintype.card V) (shiftC ((e : ℤ) - e₀) cc) / cc.base.D + 1
    omega
  · refine List.all_eq_true.mpr fun c hc' => ?_
    obtain ⟨cc, hcc, rfl⟩ := List.mem_map.mp hc'
    exact (each cc hcc).2

/-- The same with the box computed and run through in one check. -/
theorem no_excess_of_range_cuts {e₀ : ℕ} (DW : ℤ) (win : List (ℤ × ℤ)) (cs : List CCert)
    (hc : ∀ c ∈ cs, cutPos d k e₀ DW win c = true) (h1 : cutsOne d k e₀ e DW win cs = true) :
    ¬ Excess G d k e := by
  unfold cutsOne at h1
  rw [Bool.and_eq_true] at h1
  refine no_excess_of_range_cuts_box DW win cs hc _ ?_ h1.2
  unfold cutsBox
  rw [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨h1.1, rfl⟩

end LeapsInBounds.Proofs.CageWindow
