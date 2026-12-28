module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageWindowThree
public import LeapsInBounds.Proofs.CageRange_13_7
import Mathlib.Tactic

/-!
# `n(13, 7) ≥ M(13, 3) + 10 = 2052`

`CageRange_13_7` proves `n(13, 7) ≥ M(13, 3) + 8`. The orders `M(13, 3) + e`, `8 ≤ e < 10`, are excluded
by window certificates with a fourth column (Theorem CW3, `CageWindowThree`); odd excesses have the wrong parity.
-/

public section

set_option maxHeartbeats 2000000
-- one declaration at a time: the kernel checks are large, and run in parallel they need too much memory
set_option Elab.async false

namespace LeapsInBounds.Proofs.CageThree

open LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.CageWindowThree
  LeapsInBounds.Proofs.RegularWalks LeapsInBounds.Proofs.RegularWindow

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private def w_13_3_8 : List (ℤ × ℤ) :=
  [(-53478905, -49999999), (-8284272, -1657120), (45136025, 48284272)]

private def c_13_3_8_1 : C3Cert :=
  ⟨⟨1000000000000000, [1, 0, 0],
      [[229829068980665, 0, 0, 0], [-91839907585007, -787875817291, -12968298168, 0], [20407466320005, 275324392287, 5139956547, -223384057], [-1263065027291, -20922187793, -249071177, -80800943]], 472⟩,
    5139956547, 0, [0, 0, 0], [],
    [[-51739452], [-4970696], [46710148]]⟩

private theorem k_13_3_8_1 :
    ccert3OK 13 3 8 (((moore 13 3 : ℕ) : ℤ) + ((8 : ℕ) : ℤ)) 10000000 w_13_3_8 c_13_3_8_1 = true := by
  decide +kernel

private def c_13_3_8_2 : C3Cert :=
  ⟨⟨1000000000, [-1, 0, 0],
      [[-229787072, 0, 0, 0], [91778347, 817091, 736, 0], [-20343760, -238586, -1562, 0], [1301612, 55681, 736, -21]], -470⟩,
    736, 0, [0, 0, 0], [],
    []⟩

private theorem k_13_3_8_2 :
    ccert3OK 13 3 8 (((moore 13 3 : ℕ) : ℤ) + ((8 : ℕ) : ℤ)) 10000000 w_13_3_8 c_13_3_8_2 = true := by
  decide +kernel

private def c_13_3_8_3 : C3Cert :=
  ⟨⟨10000000000000, [0, 1, 0],
      [[4646320219538, 0, 0, 0], [-200146468796, 17027419998, 1674739, -4759128], [-404848654815, -380774806, -84119664, 0], [8146586229, 304981990, 4853309, -371291]], 958⟩,
    4853309, 0, [0, 0, 0], [],
    [[-51739452], [], [46710148]]⟩

private theorem k_13_3_8_3 :
    ccert3OK 13 3 8 (((moore 13 3 : ℕ) : ℤ) + ((8 : ℕ) : ℤ)) 10000000 w_13_3_8 c_13_3_8_3 = true := by
  decide +kernel

private def c_13_3_8_4 : C3Cert :=
  ⟨⟨10000000000000, [0, -1, 0],
      [[-4646206519663, 0, 0, 0], [200160523253, -16984591428, 1419891, 0], [404858913532, 421193847, 86536341, -2369896], [-8145551935, -269459941, -2490964, -1493979]], -956⟩,
    86536341, 0, [0, 0, 0], [],
    [[-51739452], [-4970696], [46710148]]⟩

private theorem k_13_3_8_4 :
    ccert3OK 13 3 8 (((moore 13 3 : ℕ) : ℤ) + ((8 : ℕ) : ℤ)) 10000000 w_13_3_8 c_13_3_8_4 = true := by
  decide +kernel

private def c_13_3_8_5 : C3Cert :=
  ⟨⟨1000000000000, [0, 0, 1],
      [[305569652309, 0, 0, 0], [111809781462, -890921818, 4524770, 0], [20107036697, -214426358, 4524770, 0], [463415608, 12745211, -728547, -51118]], 622⟩,
    4524770, 0, [0, 0, 0], [],
    []⟩

private theorem k_13_3_8_5 :
    ccert3OK 13 3 8 (((moore 13 3 : ℕ) : ℤ) + ((8 : ℕ) : ℤ)) 10000000 w_13_3_8 c_13_3_8_5 = true := by
  decide +kernel

private def c_13_3_8_6 : C3Cert :=
  ⟨⟨100000000000000, [0, 0, -1],
      [[-30554352443351, 0, 0, 0], [-11185609311981, 91343847962, -1310408954, -25463879], [-2007774044152, 23555600488, -350524697, -6496171], [-44829528296, 810860915, 0, 0]], -620⟩,
    0, 0, [0, 0, 0], [],
    []⟩

private theorem k_13_3_8_6 :
    ccert3OK 13 3 8 (((moore 13 3 : ℕ) : ℤ) + ((8 : ℕ) : ℤ)) 10000000 w_13_3_8 c_13_3_8_6 = true := by
  decide +kernel

private def c_13_3_8_7 : C3Cert :=
  ⟨⟨1000000000000, [-1, -3, 3],
      [[-707017362548, 0, 0, 0], [487324442245, -6989349262, 29587803, 0], [161315902228, -818500065, 29587803, 0], [170456982, -44053985, -5660355, -267433]], -1479⟩,
    29587803, 0, [0, 0, 0], [],
    []⟩

private theorem k_13_3_8_7 :
    ccert3OK 13 3 8 (((moore 13 3 : ℕ) : ℤ) + ((8 : ℕ) : ℤ)) 10000000 w_13_3_8 c_13_3_8_7 = true := by
  decide +kernel

private theorem np_13_3_8 :
    noPoint (([c_13_3_8_1, c_13_3_8_2, c_13_3_8_3, c_13_3_8_4, c_13_3_8_5, c_13_3_8_6, c_13_3_8_7].map C3Cert.base).map fun c => (c.w, c.limit))
      [(471, 471), (957, 957), (621, 621)]
      (((moore 13 3 : ℕ) : ℤ) + ((8 : ℕ) : ℤ) - 1) [] = true := by
  decide +kernel

theorem no_excess_13_3_8 : ¬ Excess G 13 3 8 :=
  no_excess_of_cuts3 10000000 w_13_3_8 [c_13_3_8_1, c_13_3_8_2, c_13_3_8_3, c_13_3_8_4, c_13_3_8_5, c_13_3_8_6, c_13_3_8_7]
    [(471, 471), (957, 957), (621, 621)]
    (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨k_13_3_8_1, k_13_3_8_2, k_13_3_8_3, k_13_3_8_4, k_13_3_8_5, k_13_3_8_6, k_13_3_8_7, fun _ h => nomatch h⟩)
    np_13_3_8

/-- `n(13, 7) ≥ M(13, 3) + 10 = 2052`. -/
theorem lower_13_7 : Cage.LowerBound 13 7 2052 := by
  refine lower_of_prior_odd 13 3 8 10 2050 2052 (by decide) (by omega)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) LeapsInBounds.Proofs.CageRange.lower_13_7
    fun e h1 h2 even m G _ h => ?_
  interval_cases e
  · exact no_excess_13_3_8 h
  · exact absurd even (by decide)

end LeapsInBounds.Proofs.CageThree
