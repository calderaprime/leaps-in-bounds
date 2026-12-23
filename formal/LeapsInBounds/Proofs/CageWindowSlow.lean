module

public import LeapsInBounds.Proofs.CageWindowCert
import Mathlib.Tactic

/-!
# Cage window certificates with small margins

`posF` (`RegularWindowFast`) drops the high terms of the polynomial before each bisection; that can
fail for a certificate whose margin on a window is very small. `posAny` tries it window by window
and falls back on the full test `checkOn` (`RegularWindowPoly`). `ccertOKs`, `cage_cert_sum_s`,
`cellOKs` and `no_excess_of_cert_s` are `ccertOK`, `cage_cert_sum`, `cellOK` and
`no_excess_of_cert` (`CageWindowCert`) with this test.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace LeapsInBounds.Proofs.CageWindow

open SimpleGraph Finset LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.RegularWindow

/-- `C ≥ D w_s` on window `s`, by the fast test or else by the full one. -/
def posAny (d k e : ℕ) (DW : ℤ) (win : List (ℤ × ℤ)) (c : Cert) : Bool :=
  allBelow (fun s =>
    checkT keep (hsub (wa win s) (wb win s - wa win s) DW
      (padd (cpoly d k e c) [-(c.D * c.wt s)])) ||
    checkOn DW (wa win s) (wb win s) (padd (cpoly d k e c) [-(c.D * c.wt s)])) k

lemma pos_of_checkT {d k e : ℕ} {DW : ℤ} {win : List (ℤ × ℤ)} {c : Cert} {s : ℕ}
    (h : checkT keep (hsub (wa win s) (wb win s - wa win s) DW
      (padd (cpoly d k e c) [-(c.D * c.wt s)])) = true) (hW : 0 < DW)
    (hab : wa win s < wb win s) (x : ℝ) (ha : (wa win s : ℝ) / DW ≤ x)
    (hb : x ≤ (wb win s : ℝ) / DW) : (c.D : ℝ) * c.wt s ≤ peval (cpoly d k e c) x := by
  have hW' : (0 : ℝ) < DW := by exact_mod_cast hW
  set a := wa win s
  set b := wb win s
  have hab' : (0 : ℝ) < b - a := by rw [sub_pos]; exact_mod_cast hab
  rw [div_le_iff₀ hW'] at ha
  rw [le_div_iff₀ hW'] at hb
  set t : ℝ := (DW * x - a) / (b - a) with ht
  have t0 : 0 ≤ t := div_nonneg (by linarith) hab'.le
  have t1 : t ≤ 1 := by rw [ht, div_le_one hab']; linarith
  set F := padd (cpoly d k e c) [-(c.D * c.wt s)] with hF
  have h1 := checkT_sound keep _ h t t0 t1
  have e1 := peval_hsub a (b - a) DW hW'.ne' t F
  have ex : ((a : ℝ) + ((b - a : ℤ) : ℝ) * t) / DW = x := by
    rw [ht]; push_cast
    rw [mul_div_cancel₀ _ hab'.ne']
    field_simp
    ring
  rw [ex] at e1
  have h2 : 0 ≤ (DW : ℝ) ^ F.length * peval F x := by
    rw [← e1]; exact mul_nonneg hW'.le h1
  have h3 := nonneg_of_mul_nonneg_right h2 (pow_pos hW' _)
  rw [hF, peval_padd] at h3
  simp only [peval, mul_zero, add_zero, Int.cast_neg, Int.cast_mul] at h3
  linarith

lemma pos_of_checkOn {d k e : ℕ} {DW : ℤ} {win : List (ℤ × ℤ)} {c : Cert} {s : ℕ}
    (h : checkOn DW (wa win s) (wb win s) (padd (cpoly d k e c) [-(c.D * c.wt s)]) = true)
    (hW : 0 < DW) (hab : wa win s < wb win s) (x : ℝ) (ha : (wa win s : ℝ) / DW ≤ x)
    (hb : x ≤ (wb win s : ℝ) / DW) : (c.D : ℝ) * c.wt s ≤ peval (cpoly d k e c) x := by
  have h1 := checkOn_sound hW hab h x ha hb
  rw [peval_padd] at h1
  simp only [peval, mul_zero, add_zero, Int.cast_neg, Int.cast_mul] at h1
  linarith

lemma posAny_sound {d k e : ℕ} {DW : ℤ} {win : List (ℤ × ℤ)} {c : Cert}
    (h : posAny d k e DW win c = true) (hW : 0 < DW) {s : ℕ} (hs : s < k)
    (hab : wa win s < wb win s) (x : ℝ) (ha : (wa win s : ℝ) / DW ≤ x)
    (hb : x ≤ (wb win s : ℝ) / DW) : (c.D : ℝ) * c.wt s ≤ peval (cpoly d k e c) x := by
  have h1 := of_allBelow h s hs
  rw [Bool.or_eq_true] at h1
  rcases h1 with h1 | h1
  · exact pos_of_checkT h1 hW hab x ha hb
  · exact pos_of_checkOn h1 hW hab x ha hb

/-- `ccertOK` with `posAny`. -/
def ccertOKs (d k e : ℕ) (n DW : ℤ) (win : List (ℤ × ℤ)) (c : CCert) : Bool :=
  decide (0 < c.base.D) && shapeOK k c.base && capOK k c && posAny d k e DW win c.base &&
    decide (cageU d k e n c < c.base.limit * c.base.D)

/-- `cage_cert_sum` with `posAny`. -/
theorem cage_cert_sum_s {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d k e : ℕ} (h : Excess G d k e) {DW : ℤ} {win : List (ℤ × ℤ)}
    (hw : winOK d k e DW win = true) : ∃ N : ℕ → ℕ,
      ∑ s ∈ range k, N s + 1 = Fintype.card V ∧ ∀ c : CCert,
        ccertOKs d k e (Fintype.card V) DW win c = true →
          ∑ s ∈ range k, c.base.wt s * (N s : ℤ) < c.base.limit := by
  obtain ⟨hW, W⟩ := windows_of_winOK hw
  obtain ⟨N, total, H⟩ := cage_sum h W
  refine ⟨N, total, fun c hc => ?_⟩
  unfold ccertOKs at hc
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hD, hshape⟩, hcap⟩, hpos⟩, hbound⟩ := hc
  have hW' : (0 : ℝ) < DW := by exact_mod_cast hW
  have hab : ∀ s < k, wa win s < wb win s := fun s hs => by
    have := (div_lt_div_iff_of_pos_right hW').mp (W.lt s hs)
    exact_mod_cast this
  have key := H c hshape hcap fun s hs x ha hb => posAny_sound hpos hW hs (hab s hs) x ha hb
  have lt : c.base.D * ∑ s ∈ range k, c.base.wt s * (N s : ℤ) < c.base.D * c.base.limit := by
    rw [mul_comm c.base.D c.base.limit]
    exact lt_of_le_of_lt key hbound
  exact lt_of_mul_lt_mul_left lt hD.le

/-- `cellOK` with `posAny`. -/
def cellOKs (d k e : ℕ) (DW : ℤ) (win : List (ℤ × ℤ)) (c₁ c₂ : CCert) : Bool :=
  winOK d k e DW win && ccertOKs d k e ((moore d k : ℤ) + e) DW win c₁ &&
    ccertOKs d k e ((moore d k : ℤ) + e) DW win c₂ &&
    allBelow (fun s => decide (c₂.base.wt s = -c₁.base.wt s)) k &&
    decide (c₁.base.limit + c₂.base.limit ≤ 1)

/-- `no_excess_of_cert` with `posAny`. -/
theorem no_excess_of_cert_s {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d k e : ℕ} (DW : ℤ) (win : List (ℤ × ℤ)) (c₁ c₂ : CCert)
    (hc : cellOKs d k e DW win c₁ c₂ = true) : ¬ Excess G d k e := by
  intro h
  have hn : (moore d k : ℤ) + e = Fintype.card V := by have := h.card; omega
  unfold cellOKs at hc
  rw [hn] at hc
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hw, h1⟩, h2⟩, hopp⟩, hlim⟩ := hc
  obtain ⟨N, -, H⟩ := cage_cert_sum_s h hw
  have b1 := H c₁ h1
  have b2 := H c₂ h2
  have neg : ∑ s ∈ range k, c₂.base.wt s * (N s : ℤ) =
      -∑ s ∈ range k, c₁.base.wt s * (N s : ℤ) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun s hs => ?_
    rw [of_decide_eq_true (of_allBelow hopp s (mem_range.mp hs)), neg_mul]
  omega

end LeapsInBounds.Proofs.CageWindow
