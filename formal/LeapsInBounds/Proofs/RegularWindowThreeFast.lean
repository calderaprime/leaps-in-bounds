module

public import LeapsInBounds.Proofs.RegularWindowFast
public import LeapsInBounds.Proofs.RegularWindowThreeGraph
import Mathlib.Tactic

/-!
# Window certificates for `e ≤ 2d + 1` with the faster positivity check

The same statements as `cert_sum_three` and `no_reg_of_cert3`, with `certOKF` (`RegularWindowFast`)
in place of `certOK`.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.RegularWindow

open SimpleGraph Finset LeapsInBounds.Proofs.RegularWalks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {d k e : ℕ}

/-- Each certificate bounds a weighted count of the eigenvalues in the windows. -/
theorem cert_sum_threeF {r s : ℕ} (h : Reg G d k e) (F : ThreeFacts G d k e r s) (hk : 4 ≤ k)
    {DW : ℤ} {win : List (ℤ × ℤ)} (hw : winOK d k e DW win = true) : ∃ N : ℕ → ℕ,
      ∑ s ∈ range k, N s + 1 = Fintype.card V ∧ ∀ c : Cert,
        certOKF d k e (Fintype.card V) (budgetThree d k e (Fintype.card V) c) DW win c = true →
          ∑ s ∈ range k, c.wt s * (N s : ℤ) < c.limit :=
  cert_sum_fast h F.diag F.tr0 (budgetThree d k e (Fintype.card V)) (budgetThree_spec h F hk) hw

def checkCert3F (d k e : ℕ) (DW : ℤ) (win : List (ℤ × ℤ)) (c₁ c₂ : Cert) : Bool :=
  rangeThree d k e && winOK d k e DW win &&
    pairF k (fun c => certOKF d k e ((moore d k : ℤ) - e)
      (budgetThree d k e ((moore d k : ℤ) - e) c) DW win c) c₁ c₂

/-- **Exclusion by certificate**, `e ≤ 2d + 1`, faster check. -/
theorem no_reg_of_cert3F (DW : ℤ) (win : List (ℤ × ℤ)) (c₁ c₂ : Cert)
    (hc : checkCert3F d k e DW win c₁ c₂ = true) : ¬ Reg G d k e := by
  intro h
  have hn : (moore d k : ℤ) - e = Fintype.card V := by have := h.card; omega
  unfold checkCert3F rangeThree at hc
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hd, hk, he⟩, hw⟩, hc⟩ := hc
  rw [hn] at hc
  obtain ⟨r, s, F⟩ := three_facts h hd hk he
  obtain ⟨N, -, H⟩ := cert_sum_threeF h F hk hw
  exact false_of_pairF hc N H

end LeapsInBounds.Proofs.RegularWindow
