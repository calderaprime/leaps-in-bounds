module
public import LeapsInBounds.Proofs.BookRamsey713.S0O
public import LeapsInBounds.Proofs.BookRamseyClasses.Cover6
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey713
open LeapsInBounds.Proofs.BookRamseyClasses LeapsInBounds.Proofs.BookRamseyRooted
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
theorem S0w0 : chkS S0L 40 S0Off S0S ((reps6.drop 0).take 64) = true := by decide +kernel
theorem S0w1 : chkS S0L 40 S0Off S0S ((reps6.drop 64).take 64) = true := by decide +kernel
theorem S0w2 : chkS S0L 40 S0Off S0S ((reps6.drop 128).take 64) = true := by decide +kernel
theorem S0w3 : chkS S0L 40 S0Off S0S ((reps6.drop 192).take 64) = true := by decide +kernel
theorem S0w4 : chkS S0L 40 S0Off S0S ((reps6.drop 256).take 64) = true := by decide +kernel
theorem S0w5 : chkS S0L 40 S0Off S0S ((reps6.drop 320).take 64) = true := by decide +kernel
theorem S0w6 : chkS S0L 40 S0Off S0S ((reps6.drop 384).take 64) = true := by decide +kernel
theorem S0w7 : chkS S0L 40 S0Off S0S ((reps6.drop 448).take 64) = true := by decide +kernel
theorem S0w8 : chkS S0L 40 S0Off S0S ((reps6.drop 512).take 64) = true := by decide +kernel
theorem S0w9 : chkS S0L 40 S0Off S0S ((reps6.drop 576).take 64) = true := by decide +kernel
theorem S0w10 : chkS S0L 40 S0Off S0S ((reps6.drop 640).take 64) = true := by decide +kernel
theorem S0w11 : chkS S0L 40 S0Off S0S ((reps6.drop 704).take 64) = true := by decide +kernel
theorem S0w12 : chkS S0L 40 S0Off S0S ((reps6.drop 768).take 64) = true := by decide +kernel
theorem S0w13 : chkS S0L 40 S0Off S0S ((reps6.drop 832).take 64) = true := by decide +kernel
theorem S0w14 : chkS S0L 40 S0Off S0S ((reps6.drop 896).take 64) = true := by decide +kernel
theorem S0w15 : chkS S0L 40 S0Off S0S ((reps6.drop 960).take 64) = true := by decide +kernel
end LeapsInBounds.Proofs.BookRamsey713
