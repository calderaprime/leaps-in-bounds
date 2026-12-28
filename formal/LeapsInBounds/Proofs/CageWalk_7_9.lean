module

public import LeapsInBounds.Statements.Cage
public import LeapsInBounds.Proofs.CageWindowWalk
import Mathlib.Tactic

/-!
# `n(7, 9) ≥ M(7, 4) + 10 = 1824`

Every even excess from the Moore order `M(7, 4) = 1814` up to the bound is excluded by window
certificates with walk rows (Theorem CWW, `CageWindowWalk`): 7 certificates in 1 group(s),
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
  [(-42192868,-40504002),(-21001785,-16952632),(9999999,13671343),(37834444,39145501)]
private def c0_0 : C3Cert :=
  ⟨⟨100000000000000,[-2,-1,-2,2],[[-87743948946252,0,0,0],[36502487550425,-461199321865,635300155,
  0],[13641856752240,-92536334426,635300155,0],[5831479950876,-31428854922,446446855,-539943],
  [42595412551,-1858669374,-148563157,-5269220],[-246294028,0,-123147014,0],[-241154,0,-120577,
  0]],0⟩,635300155,0,[],[],[[-41348435],[],[11835671]]⟩
private theorem p0_0 : posRW 7 4 8 10000000 w0 c0_0 = true := by decide +kernel
private def c0_1 : C3Cert :=
  ⟨⟨100000000000000,[1,0,0,0],[[14060839619266,0,0,0],[-8264557602341,50831367050,-1648701126,
  -7667675],[3426860337530,-44515379386,68215319,0],[-921743988946,13807134017,-256899085,
  -4326594],[129280672750,-2939038261,-28631179,0],[],[0,0,-22908762,0]],0⟩,68215319,0,[],[],
  [[-41348435],[-18977209]]⟩
private theorem p0_1 : posRW 7 4 8 10000000 w0 c0_1 = true := by decide +kernel
private def c0_2 : C3Cert :=
  ⟨⟨10000000000000,[-1,0,0,0],[[-1405391154928,0,0,0],[825938900220,-4935409156,14509585,
  -2655123],[-342475002658,4491879549,-66152844,0],[92110255976,-1307627172,14509585,0],
  [-12906686977,360338980,-11356383,-117233]],0⟩,14509585,0,[],[],[]⟩
private theorem p0_2 : posRW 7 4 8 10000000 w0 c0_2 = true := by decide +kernel
private def c0_3 : C3Cert :=
  ⟨⟨100000000000000,[0,1,0,0],[[31627206438326,0,0,0],[-8451481283594,-197307880978,-2453462971,
  0],[-2433135134507,59150758734,-1120791135,-24056153],[2351809207672,7998673874,218014303,
  -2614243],[-167841111533,1470445163,-146909426,0],[0,0,-78052265,0]],0⟩,218014303,0,[],[],[[],
  [-18977209]]⟩
private theorem p0_3 : posRW 7 4 8 10000000 w0 c0_3 = true := by decide +kernel
private def c0_4 : C3Cert :=
  ⟨⟨100000000000,[0,0,1,0],[[34167976716,0,0,0],[5464522110,215712000,83798,-69745],[-5004629760,
  25590274,-16930,0],[-2299619861,-9506164,-753769,0],[-11364430,4711106,83798,-4854]],0⟩,83798,0,
  [],[],[]⟩
private theorem p0_4 : posRW 7 4 8 10000000 w0 c0_4 = true := by decide +kernel
private def c0_5 : C3Cert :=
  ⟨⟨1000000000000000,[0,0,-1,0],[[-341598199466929,0,0,0],[-54763532274760,-2121091823690,
  -25597408742,0],[50135474950573,-229264675401,1420820486,0],[23009598714978,124344886918,
  1420820486,-62780961],[146256695691,-18266056130,-649779783,-833973],[0,0,-705564913,0],[0,0,
  -57324898,0]],0⟩,1420820486,0,[],[],[[-41348435],[-18977209]]⟩
private theorem p0_5 : posRW 7 4 8 10000000 w0 c0_5 = true := by decide +kernel
private def c0_6 : C3Cert :=
  ⟨⟨100000000000000,[0,0,0,-1],[[-20157104007162,0,0,0],[-11238976555052,66116046365,-830353737,
  -14067718],[-4019306963707,37921951318,-506884307,-8450092],[-870482015028,9844318100,
  -125003660,-2531825],[-52804904962,815657082,0,0]],0⟩,0,0,[],[],[]⟩
private theorem p0_6 : posRW 7 4 8 10000000 w0 c0_6 = true := by decide +kernel
private def l0 : List C3Cert :=
  [c0_0,c0_1,c0_2,c0_3,c0_4,c0_5,c0_6]
private theorem p0 : ∀ c ∈ l0, posRW 7 4 8 10000000 w0 c = true := by
  unfold l0; simp only [List.forall_mem_cons]
  exact ⟨p0_0, p0_1, p0_2, p0_3, p0_4, p0_5, p0_6, fun _ h => nomatch h⟩
private theorem r0_0 : rangeW 7 4 8 10000000 w0 l0
    [0,2,4,6,8] = true := by decide +kernel

/-- `n(7, 9) ≥ M(7, 4) + 10 = 1824`. -/
theorem lower_7_9 : Cage.LowerBound 7 9 1824 := by
  refine lower_of_no_excess_odd 7 4 10 1824 (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) fun e he ev m G _ h => ?_
  interval_cases e
  · exact no_excess_of_rangeW p0 r0_0 (by decide) h
  · exact absurd ev (by decide)
  · exact no_excess_of_rangeW p0 r0_0 (by decide) h
  · exact absurd ev (by decide)
  · exact no_excess_of_rangeW p0 r0_0 (by decide) h
  · exact absurd ev (by decide)
  · exact no_excess_of_rangeW p0 r0_0 (by decide) h
  · exact absurd ev (by decide)
  · exact no_excess_of_rangeW p0 r0_0 (by decide) h
  · exact absurd ev (by decide)

end LeapsInBounds.Proofs.CageWalk
