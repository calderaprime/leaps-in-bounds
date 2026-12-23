module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageEvenGraph
public import LeapsInBounds.Proofs.CageEvenRange
import Mathlib.Tactic

/-!
# `n(16, 10) ≥ M + 12 = 108494`

A graph of this kind with at most `M + 11` vertices, `M = 108482`, is bipartite
(`lower_of_no_evenExcess`); every even excess up to 10 is excluded by window certificates
(`CageEvenRange`): 2 pair(s) of certificates and 0 list(s) of cuts.
-/

set_option maxHeartbeats 2000000

namespace LeapsInBounds.Proofs.CageEven

private def w1 : List (ℤ × ℤ) := [(5580, 5881), (39119, 39420)]
private theorem hw1 : winOK 16 5 5 1000 w1 = true := by decide +kernel
private def c1_0 : ECert := ⟨10000000000, [1, 0], [7571525011, -140390589, 6770806, 680457, 9399], [-1413, 0]⟩
private theorem hp1_0 : posOK 16 5 5 1000 w1 c1_0 = true := by decide +kernel
private def c1_1 : ECert := ⟨100000000000, [-1, 0], [-75510888568, 1417496969, -66806084, -6744414, -90225], [14928, 700]⟩
private theorem hp1_1 : posOK 16 5 5 1000 w1 c1_1 = true := by decide +kernel
private theorem hn1 : pairNo 16 5 5 [0, 1, 3, 4, 5] c1_0 c1_1 = true := by decide +kernel
private def w2 : List (ℤ × ℤ) := [(5639, 5821), (39179, 39361)]
private theorem hw2 : winOK 16 5 3 1000 w2 = true := by decide +kernel
private def c2_0 : ECert := ⟨10000000000, [1, 0], [7563858818, -140902439, 6736627, 678181, 9258], [-1413, 0]⟩
private theorem hp2_0 : posOK 16 5 3 1000 w2 c2_0 = true := by decide +kernel
private def c2_1 : ECert := ⟨10000000000, [-1, 0], [-7554826035, 141503722, -6696715, -675519, -9092], [1486, 70]⟩
private theorem hp2_1 : posOK 16 5 3 1000 w2 c2_1 = true := by decide +kernel
private theorem hn2 : pairNo 16 5 3 [2] c2_0 c2_1 = true := by decide +kernel

/-- `n(16, 10) ≥ 108494`. -/
public theorem lower_16_10 : Cage.LowerBound 16 10 108494 :=
  lower_of_no_evenExcess 16 5 10 108494 (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) fun eps heps m G _ sg h => by
    have key : ∀ e < 6, e ∈ [0, 1, 3, 4, 5] ++ [2] := by decide +kernel
    have he := key eps (by omega)
    simp only [List.mem_append] at he
    rcases he with he | he
    · exact not_pair (by decide) (by decide) hw1 hp1_0 hp1_1 hn1 he h
    · exact not_pair (by decide) (by decide) hw2 hp2_0 hp2_1 hn2 he h

end LeapsInBounds.Proofs.CageEven
