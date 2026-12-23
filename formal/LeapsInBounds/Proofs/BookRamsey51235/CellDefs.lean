module

public import LeapsInBounds.Proofs.BookRamseyGen.HistR3

/-! # R(B_5, B_12) <= 35: the cell, its degree window and the cut parameters of the weighted triangle rows

The cell instance, the window `vals` (degrees `9..22`), the budget weights `fs` and parity bits `ps` (checked against
`fN`, `pN` by `histWin`), and the cut parameters `ts = 3 t` of the weighted triangle rows: `t = σ / 3 = 46 / 3` and `t = 16, ..., 22`.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey51235
open LeapsInBounds.Proofs.BookRamseyGen

instance cell : Cell := ⟨5, 12, 35, by decide, by decide, by decide, by decide⟩

/-- The degree window. -/
def vals : List ℕ := [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]

/-- The budget weights `f(d)` and the parity bits of the window. -/
def fs : List ℤ := [-136, -98, -66, -40, -20, -6, 2, 4, 0, -10, -26, -48, -76, -110]
def ps : List ℤ := [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0]

/-- Three times the cut parameters of the weighted triangle rows. -/
def ts : List ℤ := [46, 48, 51, 54, 57, 60, 63, 66]

theorem sigR_eq : sigR = 46 := by decide

theorem win_ok : histWin vals fs ps 4 = true := by decide +kernel

end LeapsInBounds.Proofs.BookRamsey51235
