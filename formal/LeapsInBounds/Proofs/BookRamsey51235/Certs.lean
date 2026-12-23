module

public import LeapsInBounds.Proofs.BookRamsey51235.Leaf0
public import LeapsInBounds.Proofs.BookRamsey51235.Leaf1
public import LeapsInBounds.Proofs.BookRamsey51235.Leaf2
public import LeapsInBounds.Proofs.BookRamsey51235.Leaf3
public import LeapsInBounds.Proofs.BookRamsey51235.Leaf4
public import LeapsInBounds.Proofs.BookRamsey51235.Leaf5
public import LeapsInBounds.Proofs.BookRamsey51235.Leaf6
public import LeapsInBounds.Proofs.BookRamsey51235.Leaf7
public import LeapsInBounds.Proofs.BookRamsey51235.Leaf8

/-!
# R(B_5, B_12) <= 35: the leaf test of the enumeration

`certs` lists the 888 histograms left by the enumeration pruned by the weighted triangle rows, each with its leaf list. `covS` accepts a
histogram only if it is one of them, and `covS_sound` reduces it to the three `special` histograms.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey51235
open LeapsInBounds.Proofs.BookRamseyGen

/-- The leaf data, in the order of the enumeration. -/
def certs : List (List ℕ × List ℕ) :=
  dat0 ++ dat1 ++ dat2 ++ dat3 ++ dat4 ++ dat5 ++ dat6 ++ dat7 ++ dat8 ++ dat9 ++ dat10 ++ dat11 ++ dat12 ++ dat13 ++ dat14 ++ dat15 ++ dat16 ++ dat17 ++ dat18 ++ dat19 ++ dat20 ++ dat21 ++ dat22 ++ dat23 ++ dat24 ++ dat25 ++ dat26 ++ dat27 ++ dat28 ++ dat29 ++ dat30 ++ dat31 ++ dat32 ++ dat33 ++ dat34 ++ dat35 ++ dat36 ++ dat37 ++ dat38 ++ dat39 ++ dat40 ++ dat41 ++ dat42 ++ dat43 ++ dat44 ++ dat45 ++ dat46 ++ dat47 ++ dat48 ++ dat49 ++ dat50 ++ dat51 ++ dat52 ++ dat53 ++ dat54 ++ dat55 ++ dat56 ++ dat57 ++ dat58 ++ dat59 ++ dat60 ++ dat61 ++ dat62 ++ dat63 ++ dat64 ++ dat65 ++ dat66 ++ dat67 ++ dat68 ++ dat69 ++ dat70 ++ dat71 ++ dat72 ++ dat73 ++ dat74 ++ dat75 ++ dat76 ++ dat77 ++ dat78 ++ dat79 ++ dat80 ++ dat81 ++ dat82

/-- The leaf test of the enumeration: `hv` is a histogram of `certs`. -/
def covS (hv : List ℕ) : Bool := (certs.map Prod.fst).contains (spOf hv) && hvOf (spOf hv) == hv

theorem certs_ok : certs.all leafOK = true := by
  simp only [certs, List.all_append, dat0_ok, dat1_ok, dat2_ok, dat3_ok, dat4_ok, dat5_ok, dat6_ok, dat7_ok, dat8_ok, dat9_ok, dat10_ok, dat11_ok, dat12_ok, dat13_ok, dat14_ok, dat15_ok, dat16_ok, dat17_ok, dat18_ok, dat19_ok, dat20_ok, dat21_ok, dat22_ok, dat23_ok, dat24_ok, dat25_ok, dat26_ok, dat27_ok, dat28_ok, dat29_ok, dat30_ok, dat31_ok, dat32_ok, dat33_ok, dat34_ok, dat35_ok, dat36_ok, dat37_ok, dat38_ok, dat39_ok, dat40_ok, dat41_ok, dat42_ok, dat43_ok, dat44_ok, dat45_ok, dat46_ok, dat47_ok, dat48_ok, dat49_ok, dat50_ok, dat51_ok, dat52_ok, dat53_ok, dat54_ok, dat55_ok, dat56_ok, dat57_ok, dat58_ok, dat59_ok, dat60_ok, dat61_ok, dat62_ok, dat63_ok, dat64_ok, dat65_ok, dat66_ok, dat67_ok, dat68_ok, dat69_ok, dat70_ok, dat71_ok, dat72_ok, dat73_ok, dat74_ok, dat75_ok, dat76_ok, dat77_ok, dat78_ok, dat79_ok, dat80_ok, dat81_ok, dat82_ok, Bool.and_self]

/-- A histogram accepted by `covS` has no graph, once the three special ones have none. -/
theorem covS_sound (h1 : NoHist vals h1434) (h2 : NoHist vals h1432) (h3 : NoHist vals h1430) :
    ∀ hv, covS hv = true → NoHist vals hv := by
  intro hv h
  simp only [covS, Bool.and_eq_true, List.contains_iff_mem, List.mem_map, beq_iff_eq] at h
  obtain ⟨⟨e, he, hs⟩, hh⟩ := h
  have hk := List.all_eq_true.mp certs_ok e he
  rw [← hh, ← hs]
  simp only [leafOK, Bool.or_eq_true] at hk
  rcases hk with hk | hk
  · simp only [special, Bool.or_eq_true, beq_iff_eq] at hk
    rcases hk with (hk | hk) | hk <;> rw [hk] <;> assumption
  · exact leafR_sound _ _ hk

end LeapsInBounds.Proofs.BookRamsey51235
