module

public import LeapsInBounds.Proofs.BookRamseyRow4.Local

@[expose] public section

set_option linter.unusedSectionVars false

/-!
# The page rules of a regular colouring with `2k = n + 13`

Let `A` be `k`-regular with `2k = n + 13` and `N + 14 < 4k` (so there is no red `K_4`). For every red edge `ox`:

* `pages_blue`: two pages of `ox` are blue to each other;
* `two_pages` (`c_ox = 2`): the four spokes are tight and the two pages are blue with `D = 0`;
* `three_pages` (`c_ox = 3`): for any two pages `y, z`, `D_oy + D_oz + D_xy + D_xz + D_yz ≤ 1`;
* `one_page` (`c_ox = 1`): the two other edges of the triangle on the page have exactly one page.

Each is the two-page bound `two_page_D` at the root `o`, with all degrees `k`.
-/

namespace LeapsInBounds.Proofs.BookRamseyRow4

open Finset LeapsInBounds.Proofs.BookRamseyWeighted

variable {N : ℕ} {A : Fin N → Fin N → ℤ}

/-- The pages of the pair `o, x`. -/
def pages (A : Fin N → Fin N → ℤ) (o x : Fin N) : Finset (Fin N) := univ.filter (fun z => A o z = 1 ∧ A x z = 1)

section

variable {n k : ℤ} (h : Avoiding 3 (n - 1) A)
include h

theorem card_pages (o x : Fin N) : ((pages A o x).card : ℤ) = common A o x := by
  unfold pages common
  rw [card_filter]
  push_cast
  apply sum_congr rfl; intro z _
  rw [h.symm z x]
  rcases h.binary o z with e1 | e1 <;> rcases h.binary x z with e2 | e2 <;> simp [e1, e2]

theorem mem_pages {o x z : Fin N} : z ∈ pages A o x ↔ A o z = 1 ∧ A x z = 1 := by
  simp [pages]

/-- A second page. -/
theorem other_page {o x y : Fin N} (_hy : y ∈ pages A o x) (h2 : 2 ≤ common A o x) :
    ∃ z ∈ pages A o x, z ≠ y := by
  have : 1 < (pages A o x).card := by have := card_pages h o x; omega
  exact exists_mem_ne this y

/-- Some page. -/
theorem some_page {o x : Fin N} (h1 : 1 ≤ common A o x) : ∃ y, y ∈ pages A o x := by
  have : 0 < (pages A o x).card := by have := card_pages h o x; omega
  obtain ⟨y, hy⟩ := card_pos.mp this
  exact ⟨y, hy⟩

theorem common_comm (x y : Fin N) : common A x y = common A y x := by
  unfold common; exact sum_congr rfl (fun l _ => by rw [h.symm x l, h.symm l y]; ring)

/-- On a red pair, `c = 3 - D`. -/
theorem common_red {x y : Fin N} (hxy : A x y = 1) : common A x y = 3 - deficit 3 (n - 1) A x y :=
  red_common h x y hxy

variable (hreg : ∀ v, deg A v = k) (h2k : 2 * k = n + 13) (hK4 : (N : ℤ) + 14 < 4 * k)
include hreg h2k hK4

/-- Two pages of a red edge are blue to each other. -/
theorem pages_blue {o x y z : Fin N} (hox : A o x = 1) (hy : y ∈ pages A o x) (hz : z ∈ pages A o x) :
    A y z = 0 := by
  rw [mem_pages h] at hy hz
  rcases h.binary y z with e | e
  · exact e
  · exfalso
    have := k4_sum h hox hy.1 hz.1 hy.2 hz.2 e
    rw [hreg, hreg, hreg, hreg] at this
    linarith

/-- The two-page bound at a regular colouring with `2k = n + 13`. -/
theorem page_slack {o x y z : Fin N} (hox : A o x = 1) (hy : y ∈ pages A o x) (hz : z ∈ pages A o x)
    (hne : y ≠ z) :
    deficit 3 (n - 1) A o y + deficit 3 (n - 1) A o z + deficit 3 (n - 1) A x y + deficit 3 (n - 1) A x z +
      deficit 3 (n - 1) A y z ≤ common A o x - 2 := by
  have yz := pages_blue h hreg h2k hK4 hox hy hz
  rw [mem_pages h] at hy hz
  have tp := two_page_D n h hox hy.1 hz.1 hy.2 hz.2 yz hne
  rw [hreg, hreg, common_red h hy.1, common_red h hz.1] at tp
  linarith

/-- A red edge with one page: the two other edges of its triangle have one page each. -/
theorem one_page {o x w : Fin N} (hox : A o x = 1) (h1 : common A o x = 1) (hw : w ∈ pages A o x) :
    common A o w = 1 ∧ common A x w = 1 := by
  have hw' := (mem_pages h).mp hw
  have hxo : A x o = 1 := by rw [h.symm]; exact hox
  have Dox : deficit 3 (n - 1) A o x = 2 := by have := common_red h hox; omega
  have Dxo : deficit 3 (n - 1) A x o = 2 := by have := common_red h hxo; rw [common_comm h] at this; omega
  have nn := fun a c => deficit_nonnegative h (r := 3) (b := n - 1) a c
  constructor
  · have xp : x ∈ pages A o w := (mem_pages h).mpr ⟨hox, by rw [h.symm]; exact hw'.2⟩
    have lo : 1 ≤ common A o w := by have := card_pages h o w; have := card_pos.mpr ⟨x, xp⟩; omega
    by_contra hne
    obtain ⟨z, hz, hzx⟩ := other_page h xp (by omega)
    have := page_slack h hreg h2k hK4 hw'.1 xp hz (Ne.symm hzx)
    have := common_red h hw'.1
    have := nn o z; have := nn w x; have := nn w z; have := nn x z
    have := h.red_cap o w hw'.1
    omega
  · have op : o ∈ pages A x w := (mem_pages h).mpr ⟨hxo, by rw [h.symm]; exact hw'.1⟩
    have lo : 1 ≤ common A x w := by have := card_pages h x w; have := card_pos.mpr ⟨o, op⟩; omega
    by_contra hne
    obtain ⟨z, hz, hzo⟩ := other_page h op (by omega)
    have := page_slack h hreg h2k hK4 hw'.2 op hz (Ne.symm hzo)
    have := nn x z; have := nn w o; have := nn w z; have := nn o z
    have := h.red_cap x w hw'.2
    omega

end

end LeapsInBounds.Proofs.BookRamseyRow4
