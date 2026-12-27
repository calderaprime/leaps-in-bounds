module
public import LeapsInBounds.Proofs.BookRamsey713.Data
public import LeapsInBounds.Proofs.BookRamseyClasses.Cover5
public import LeapsInBounds.Proofs.BookRamseyClasses.Sym
@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey713
open LeapsInBounds.Proofs.BookRamseyClasses LeapsInBounds.Proofs.BookRamseyRooted
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
def b0 : List Case := [cmax_14,cmax_15,cmax_16,cmax_17,cmax_20,cmax_21,cmax_22,cmax_23,cmax_24,cmax_25,cmax_26,cmin18_10,cmin18_11,cmin18_12,cmin18_13,cmin18_14,cmin18_15,cmin18_16,cmin18_17,cmin18_9,cmin19_10,cmin19_11,cmin19_12,cmin19_13,cmin19_14,cmin19_15,cmin19_8,cmin19_9]
theorem omax_14 : caseOk 5 90 40 cmax_14 = true := by decide +kernel
theorem omax_15 : caseOk 5 90 40 cmax_15 = true := by decide +kernel
theorem omax_16 : caseOk 5 90 40 cmax_16 = true := by decide +kernel
theorem omax_17 : caseOk 5 90 40 cmax_17 = true := by decide +kernel
theorem omax_20 : caseOk 5 90 40 cmax_20 = true := by decide +kernel
theorem omax_21 : caseOk 5 90 40 cmax_21 = true := by decide +kernel
theorem omax_22 : caseOk 5 90 40 cmax_22 = true := by decide +kernel
theorem omax_23 : caseOk 5 90 40 cmax_23 = true := by decide +kernel
theorem omax_24 : caseOk 5 90 40 cmax_24 = true := by decide +kernel
theorem omax_25 : caseOk 5 90 40 cmax_25 = true := by decide +kernel
theorem omax_26 : caseOk 5 90 40 cmax_26 = true := by decide +kernel
theorem omin18_10 : caseOk 5 90 40 cmin18_10 = true := by decide +kernel
theorem omin18_11 : caseOk 5 90 40 cmin18_11 = true := by decide +kernel
theorem omin18_12 : caseOk 5 90 40 cmin18_12 = true := by decide +kernel
theorem omin18_13 : caseOk 5 90 40 cmin18_13 = true := by decide +kernel
theorem omin18_14 : caseOk 5 90 40 cmin18_14 = true := by decide +kernel
theorem omin18_15 : caseOk 5 90 40 cmin18_15 = true := by decide +kernel
theorem omin18_16 : caseOk 5 90 40 cmin18_16 = true := by decide +kernel
theorem omin18_17 : caseOk 5 90 40 cmin18_17 = true := by decide +kernel
theorem omin18_9 : caseOk 5 90 40 cmin18_9 = true := by decide +kernel
theorem omin19_10 : caseOk 5 90 40 cmin19_10 = true := by decide +kernel
theorem omin19_11 : caseOk 5 90 40 cmin19_11 = true := by decide +kernel
theorem omin19_12 : caseOk 5 90 40 cmin19_12 = true := by decide +kernel
theorem omin19_13 : caseOk 5 90 40 cmin19_13 = true := by decide +kernel
theorem omin19_14 : caseOk 5 90 40 cmin19_14 = true := by decide +kernel
theorem omin19_15 : caseOk 5 90 40 cmin19_15 = true := by decide +kernel
theorem omin19_8 : caseOk 5 90 40 cmin19_8 = true := by decide +kernel
theorem omin19_9 : caseOk 5 90 40 cmin19_9 = true := by decide +kernel
theorem ok0 : b0.all (caseOk 5 90 40) = true := by
  simp only [b0, List.all_cons, List.all_nil, Bool.and_self, omax_14, omax_15, omax_16, omax_17, omax_20, omax_21, omax_22, omax_23, omax_24, omax_25, omax_26, omin18_10, omin18_11, omin18_12, omin18_13, omin18_14, omin18_15, omin18_16, omin18_17, omin18_9, omin19_10, omin19_11, omin19_12, omin19_13, omin19_14, omin19_15, omin19_8, omin19_9]
theorem w0_0 : packedOk 5 90 40 b0 ((reps5.drop 0).take 136) = true := by decide +kernel
theorem w0_1 : packedOk 5 90 40 b0 ((reps5.drop 136).take 136) = true := by decide +kernel
theorem w0_2 : packedOk 5 90 40 b0 ((reps5.drop 272).take 136) = true := by decide +kernel
theorem w0_3 : packedOk 5 90 40 b0 ((reps5.drop 408).take 136) = true := by decide +kernel
theorem wk0 (k : ℕ) (hk : k < 4) : packedOk 5 90 40 b0 ((reps5.drop (136 * k)).take 136) = true := by
  match k, hk with
  | 0, _ => exact w0_0
  | 1, _ => exact w0_1
  | 2, _ => exact w0_2
  | 3, _ => exact w0_3
  | k + 4, h => exact absurd h (by omega)
theorem ex0 (C : Case) (h : C ∈ b0) (neg : cb C.k (C.M : ℤ) 5 (fun i => C.bnd.getD i 0) < 0) : Excluded 5 C :=
  excluded_of_packed (z := 5) (by decide) (by decide) moves5 reps5 full5 90 40 shift5 (by decide) b0 (by decide) ok0 136 4 wk0 (by decide +kernel) C h neg
theorem xmax_14 : Excluded 5 cmax_14 := ex0 _ (show cmax_14 ∈ b0 from .head _) (by decide +kernel)
theorem xmax_15 : Excluded 5 cmax_15 := ex0 _ (show cmax_15 ∈ b0 from .tail _ (.head _)) (by decide +kernel)
theorem xmax_16 : Excluded 5 cmax_16 := ex0 _ (show cmax_16 ∈ b0 from .tail _ (.tail _ (.head _))) (by decide +kernel)
theorem xmax_17 : Excluded 5 cmax_17 := ex0 _ (show cmax_17 ∈ b0 from .tail _ (.tail _ (.tail _ (.head _)))) (by decide +kernel)
theorem xmax_20 : Excluded 5 cmax_20 := ex0 _ (show cmax_20 ∈ b0 from .tail _ (.tail _ (.tail _ (.tail _ (.head _))))) (by decide +kernel)
theorem xmax_21 : Excluded 5 cmax_21 := ex0 _ (show cmax_21 ∈ b0 from .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (by decide +kernel)
theorem xmax_22 : Excluded 5 cmax_22 := ex0 _ (show cmax_22 ∈ b0 from .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (by decide +kernel)
theorem xmax_23 : Excluded 5 cmax_23 := ex0 _ (show cmax_23 ∈ b0 from .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (by decide +kernel)
theorem xmax_24 : Excluded 5 cmax_24 := ex0 _ (show cmax_24 ∈ b0 from .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) (by decide +kernel)
theorem xmax_25 : Excluded 5 cmax_25 := ex0 _ (show cmax_25 ∈ b0 from .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))) (by decide +kernel)
theorem xmax_26 : Excluded 5 cmax_26 := ex0 _ (show cmax_26 ∈ b0 from .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))) (by decide +kernel)
theorem xmin18_10 : Excluded 5 cmin18_10 := ex0 _ (show cmin18_10 ∈ b0 from .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))) (by decide +kernel)
theorem xmin18_11 : Excluded 5 cmin18_11 := ex0 _ (show cmin18_11 ∈ b0 from .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))) (by decide +kernel)
theorem xmin18_12 : Excluded 5 cmin18_12 := ex0 _ (show cmin18_12 ∈ b0 from .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))) (by decide +kernel)
theorem xmin18_13 : Excluded 5 cmin18_13 := ex0 _ (show cmin18_13 ∈ b0 from .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))) (by decide +kernel)
theorem xmin18_14 : Excluded 5 cmin18_14 := ex0 _ (show cmin18_14 ∈ b0 from .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))) (by decide +kernel)
theorem xmin18_15 : Excluded 5 cmin18_15 := ex0 _ (show cmin18_15 ∈ b0 from .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) (by decide +kernel)
theorem xmin18_16 : Excluded 5 cmin18_16 := ex0 _ (show cmin18_16 ∈ b0 from .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))) (by decide +kernel)
theorem xmin18_17 : Excluded 5 cmin18_17 := ex0 _ (show cmin18_17 ∈ b0 from .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))) (by decide +kernel)
theorem xmin18_9 : Excluded 5 cmin18_9 := ex0 _ (show cmin18_9 ∈ b0 from .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))) (by decide +kernel)
theorem xmin19_10 : Excluded 5 cmin19_10 := ex0 _ (show cmin19_10 ∈ b0 from .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))) (by decide +kernel)
theorem xmin19_11 : Excluded 5 cmin19_11 := ex0 _ (show cmin19_11 ∈ b0 from .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))) (by decide +kernel)
theorem xmin19_12 : Excluded 5 cmin19_12 := ex0 _ (show cmin19_12 ∈ b0 from .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))) (by decide +kernel)
theorem xmin19_13 : Excluded 5 cmin19_13 := ex0 _ (show cmin19_13 ∈ b0 from .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))) (by decide +kernel)
theorem xmin19_14 : Excluded 5 cmin19_14 := ex0 _ (show cmin19_14 ∈ b0 from .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))) (by decide +kernel)
theorem xmin19_15 : Excluded 5 cmin19_15 := ex0 _ (show cmin19_15 ∈ b0 from .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))) (by decide +kernel)
theorem xmin19_8 : Excluded 5 cmin19_8 := ex0 _ (show cmin19_8 ∈ b0 from .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))))))))))))) (by decide +kernel)
theorem xmin19_9 : Excluded 5 cmin19_9 := ex0 _ (show cmin19_9 ∈ b0 from .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))))))))))))))) (by decide +kernel)
end LeapsInBounds.Proofs.BookRamsey713
