module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageWindowWalk
import Mathlib.Tactic

/-!
# `n(14, 9) ≥ M(14, 4) + 12 = 33333`

Every excess from the Moore order `M(14, 4) = 33321` up to the bound is excluded by window
certificates with walk rows (Theorem CWW, `CageWindowWalk`): 8 certificates in 1 group(s),
each made for the largest excess of its group and used for all of them.
-/

public section

set_option maxHeartbeats 2000000
-- one declaration at a time: run in parallel the kernel checks need too much memory
set_option Elab.async false

namespace LeapsInBounds.Proofs.CageWalk

open LeapsInBounds.Proofs.CageWindow LeapsInBounds.Proofs.CageWindowThree
  LeapsInBounds.Proofs.CageWindowWalk LeapsInBounds.Proofs.RegularWalks
  LeapsInBounds.Proofs.RegularWindow

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private def w0 : List (ℤ × ℤ) :=
  [(-603134729,-596101830),(-269491939,-252142481),(180876266,197095790),(568497979,574400944)]
private def c0_0 : C3Cert :=
  ⟨⟨100000000000000,[2,-1,1,-2],[[-5082436222953,0,0,0],[-14612943460218,95237182464,1627659,
  -1038526],[-1222366895448,-3382247707,1627659,0],[-2651962290788,1805491500,-32810794,-2150],
  [48907027371,-71506387,1627659,0],[],[0,0,-77795,0]],0⟩,1627659,0,[],[],[]⟩
private theorem p0_0 : posRW 14 4 11 100000000 w0 c0_0 = true := by decide +kernel
private def c0_1 : C3Cert :=
  ⟨⟨10000000000000000,[-12,-3,-10,12],[[-41318213092651896,0,0,0],[12413800612847432,
  -42390013270336,2516903474,0],[2763152653838204,-3870355949310,5780933407,-4649971],
  [1213079415800896,-1318218373587,5131237213,0],[7229971137213,-43684973098,-777414540,-8632537],
  [-600678413,0,-600678413,0]],0⟩,5780933407,0,[],[],[]⟩
private theorem p0_1 : posRW 14 4 11 100000000 w0 c0_1 = true := by decide +kernel
private def c0_2 : C3Cert :=
  ⟨⟨10000000000000000,[1,0,0,0],[[1337592116245642,0,0,0],[-571115340780229,725816308947,
  -3828767777,-3864721],[162565649659460,-428327276045,470041170,0],[-29057156653085,90825443925,
  -373427152,-1949344],[2897876605909,-12789318582,-37409577,0],[],[0,0,-7411867,0]],0⟩,470041170,
  0,[],[],[]⟩
private theorem p0_2 : posRW 14 4 11 100000000 w0 c0_2 = true := by decide +kernel
private def c0_3 : C3Cert :=
  ⟨⟨1000000000000000,[-1,0,0,0],[[-133757453865356,0,0,0],[57109307605047,-72109745346,21184293,
  -1398801],[-16255513256596,43233380401,-110592145,0],[2905910979559,-8665035219,21184293,0],
  [-289449546497,1692255825,-9067116,-31692]],0⟩,21184293,0,[],[],[]⟩
private theorem p0_3 : posRW 14 4 11 100000000 w0 c0_3 = true := by decide +kernel
private def c0_4 : C3Cert :=
  ⟨⟨10000000000000000,[0,1,0,0],[[3327744674682165,0,0,0],[-618753907488868,-3070625693871,
  -7949867622,0],[-130387862553366,534818041374,-2035701975,-9782721],[75227337471658,66698577671,
  295494718,-1572967],[-3599816089357,7925820797,-122355329,0],[0,0,-57089843,0]],0⟩,295494718,0,
  [],[],[]⟩
private theorem p0_4 : posRW 14 4 11 100000000 w0 c0_4 = true := by decide +kernel
private def c0_5 : C3Cert :=
  ⟨⟨1000000000000000,[0,-1,0,0],[[-332769947799743,0,0,0],[61871213216229,307917683972,4786368,
  -1529906],[13041113824392,-52622759020,4786368,0],[-7521956115113,-5803792668,-113242852,
  -168133],[360998215052,65902524,4786368,0],[],[0,0,-1514708,0]],0⟩,4786368,0,[],[],[]⟩
private theorem p0_5 : posRW 14 4 11 100000000 w0 c0_5 = true := by decide +kernel
private def c0_6 : C3Cert :=
  ⟨⟨100000000000000,[0,0,1,0],[[36045792780870,0,0,0],[4805879955652,32435088929,1918453,-146621],
  [-2140047246119,2934564606,1918453,0],[-747199666920,-696422286,-10838573,0],[-10187098685,
  254615547,1918453,0],[],[0,0,-10527,0]],0⟩,1918453,0,[],[],[]⟩
private theorem p0_6 : posRW 14 4 11 100000000 w0 c0_6 = true := by decide +kernel
private def c0_7 : C3Cert :=
  ⟨⟨100000000000000000,[0,0,-1,0],[[-36045497303596601,0,0,0],[-4806472169588350,-32275049723849,
  -82567294807,0],[2140429599955992,-2774214735838,6048087803,0],[747342146101137,858261850794,
  1676242678,-27694565],[10367725015711,-93465452676,-703563755,0],[0,0,-559091552,0],[0,0,
  -17124441,0]],0⟩,6048087803,0,[],[],[]⟩
private theorem p0_7 : posRW 14 4 11 100000000 w0 c0_7 = true := by decide +kernel
private def l0 : List C3Cert :=
  [c0_0,c0_1,c0_2,c0_3,c0_4,c0_5,c0_6,c0_7]
private theorem p0 : ∀ c ∈ l0, posRW 14 4 11 100000000 w0 c = true := by
  unfold l0; simp only [List.forall_mem_cons]
  exact ⟨p0_0, p0_1, p0_2, p0_3, p0_4, p0_5, p0_6, p0_7, fun _ h => nomatch h⟩
private theorem r0_0 : rangeW 14 4 11 100000000 w0 l0
    [0,1,2,3,4,5,6,7,8,9,10,11] = true := by decide +kernel

/-- `n(14, 9) ≥ M(14, 4) + 12 = 33333`. -/
theorem lower_14_9 : Cage.LowerBound 14 9 33333 := by
  refine lower_of_no_excess 14 4 12 33333 (by decide +kernel) (by decide +kernel)
    fun e he m G _ h => ?_
  interval_cases e
  · exact no_excess_of_rangeW p0 r0_0 (by decide) h
  · exact no_excess_of_rangeW p0 r0_0 (by decide) h
  · exact no_excess_of_rangeW p0 r0_0 (by decide) h
  · exact no_excess_of_rangeW p0 r0_0 (by decide) h
  · exact no_excess_of_rangeW p0 r0_0 (by decide) h
  · exact no_excess_of_rangeW p0 r0_0 (by decide) h
  · exact no_excess_of_rangeW p0 r0_0 (by decide) h
  · exact no_excess_of_rangeW p0 r0_0 (by decide) h
  · exact no_excess_of_rangeW p0 r0_0 (by decide) h
  · exact no_excess_of_rangeW p0 r0_0 (by decide) h
  · exact no_excess_of_rangeW p0 r0_0 (by decide) h
  · exact no_excess_of_rangeW p0 r0_0 (by decide) h

end LeapsInBounds.Proofs.CageWalk
