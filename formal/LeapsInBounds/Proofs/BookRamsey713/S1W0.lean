module
public import LeapsInBounds.Proofs.BookRamsey713.S1O
public import LeapsInBounds.Proofs.BookRamseyClasses.Cover6
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey713
open LeapsInBounds.Proofs.BookRamseyClasses LeapsInBounds.Proofs.BookRamseyRooted
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
theorem S1w0 : chkS S1L 41 S1Off S1S ((reps6.drop 0).take 64) = true := by decide +kernel
theorem S1w1 : chkS S1L 41 S1Off S1S ((reps6.drop 64).take 64) = true := by decide +kernel
theorem S1w2 : chkS S1L 41 S1Off S1S ((reps6.drop 128).take 64) = true := by decide +kernel
theorem S1w3 : chkS S1L 41 S1Off S1S ((reps6.drop 192).take 64) = true := by decide +kernel
theorem S1w4 : chkS S1L 41 S1Off S1S ((reps6.drop 256).take 64) = true := by decide +kernel
theorem S1w5 : chkS S1L 41 S1Off S1S ((reps6.drop 320).take 64) = true := by decide +kernel
theorem S1w6 : chkS S1L 41 S1Off S1S ((reps6.drop 384).take 64) = true := by decide +kernel
theorem S1w7 : chkS S1L 41 S1Off S1S ((reps6.drop 448).take 64) = true := by decide +kernel
theorem S1w8 : chkS S1L 41 S1Off S1S ((reps6.drop 512).take 64) = true := by decide +kernel
theorem S1w9 : chkS S1L 41 S1Off S1S ((reps6.drop 576).take 64) = true := by decide +kernel
theorem S1w10 : chkS S1L 41 S1Off S1S ((reps6.drop 640).take 64) = true := by decide +kernel
theorem S1w11 : chkS S1L 41 S1Off S1S ((reps6.drop 704).take 64) = true := by decide +kernel
theorem S1w12 : chkS S1L 41 S1Off S1S ((reps6.drop 768).take 64) = true := by decide +kernel
theorem S1w13 : chkS S1L 41 S1Off S1S ((reps6.drop 832).take 64) = true := by decide +kernel
theorem S1w14 : chkS S1L 41 S1Off S1S ((reps6.drop 896).take 64) = true := by decide +kernel
theorem S1w15 : chkS S1L 41 S1Off S1S ((reps6.drop 960).take 64) = true := by decide +kernel
end LeapsInBounds.Proofs.BookRamsey713
