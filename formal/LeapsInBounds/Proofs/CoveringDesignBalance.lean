module
public import LeapsInBounds.Proofs.CoveringDesignStars

/-!
# Balanced intersecting triples

In a six-row link, a support and its complement cannot both occur.
Counting intersections with one support bounds its multiplicity.
If eight of fourteen columns have unique supports, the only possible
multiplicities are 3, 3 and eight ones. The two tripled supports would
force too many distinct columns through a row outside their union.
-/
@[expose] public section
namespace LeapsInBounds.Proofs.CoveringDesignBalance
open Finset LeapsInBounds.CoveringDesign CoveringDesignCounts CoveringDesignLinks
  CoveringDesignStars

variable {α β : Type} [DecidableEq α] [DecidableEq β]

theorem half (D : Finset (Finset β)) (R : Finset β) (six : R.card = 6)
    (spec : ∀ a ∈ D, a ⊆ R ∧ a.card = 3)
    (meet : ∀ a ∈ D, ∀ b ∈ D, (a ∩ b).Nonempty) : D.card ≤ 10 := by
  let E := D.image (R \ ·)
  have eq : E.card = D.card := by
    apply card_image_of_injOn
    intro a ha b hb h
    have := congrArg (R \ ·) h
    simpa only [Finset.sdiff_sdiff_eq_self (spec a ha).1, Finset.sdiff_sdiff_eq_self (spec b hb).1] using this
  have dj : Disjoint D E := by
    apply disjoint_left.mpr
    intro a ha he
    obtain ⟨b,hb,rfl⟩ := mem_image.mp he
    obtain ⟨i,hi⟩ := meet _ ha _ hb
    exact (mem_sdiff.mp (mem_inter.mp hi).1).2 (mem_inter.mp hi).2
  have sub : D ∪ E ⊆ R.powersetCard 3 := by
    intro a ha
    apply mem_powersetCard.mpr
    rcases mem_union.mp ha with h|h
    · exact spec a h
    obtain ⟨b,hb,rfl⟩ := mem_image.mp h
    exact ⟨sdiff_subset, by rw [card_sdiff_of_subset (spec _ hb).1, six, (spec _ hb).2]⟩
  have h := card_le_card sub
  rw [card_union_of_disjoint dj, eq, card_powersetCard,six,show Nat.choose 6 3 = 20 by decide] at h
  omega

theorem balance (P L : Finset α) (R : Finset β) (f : α → Finset β)
    (size : P.card = 14) (six : R.card = 6) (sub : L ⊆ P) (eight : 8 ≤ L.card)
    (uniq : ∀ x ∈ L, ∀ y ∈ P, f x = f y → x = y)
    (hf : ∀ x ∈ P, f x ⊆ R ∧ (f x).card = 3)
    (hm : ∀ x ∈ P, ∀ y ∈ P, (f x ∩ f y).Nonempty)
    (load : ∀ i ∈ R, (P.filter (i ∈ f ·)).card = 7) : False := by
  let D := P.image f
  let U := L.image f
  let H := D \ U
  let wt := fun a => (P.filter (f · = a)).card
  have spec (a) (ha : a ∈ D) : a ⊆ R ∧ a.card = 3 := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact hf x hx
  have meet (a) (ha : a ∈ D) (b) (hb : b ∈ D) : (a ∩ b).Nonempty := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    exact hm x hx y hy
  have limit := half D R six spec meet
  have tot (a) (ha : a ∈ D) : ∑ x ∈ P, (a ∩ f x).card = 21 := by
    simp only [← filter_mem_eq_inter,card_filter]
    rw [sum_comm]
    simp only [← card_filter]
    rw [sum_const_nat (m := 7) (fun i hi => load i ((spec a ha).1 hi)),(spec _ ha).2]
  have cap (a) (ha : a ∈ D) : wt a ≤ 3 := by
    have step (x) (hx : x ∈ P) :
        1 + (if f x = a then 2 else 0) ≤ (a ∩ f x).card := by
      split
      · rename_i he; rw [he,inter_self,(spec a ha).2]
      · exact card_pos.mpr (meet a ha _ (mem_image_of_mem f hx))
    have h := sum_le_sum step
    rw [tot a ha,sum_add_distrib,← sum_filter,sum_const,sum_const,
        Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,size] at h
    unfold wt
    omega
  have usub : U ⊆ D := image_mono f sub
  have usz : U.card = L.card :=
    card_image_of_injOn fun x hx y hy he => uniq _ hx _ (sub hy) he
  have one (a) (ha : a ∈ U) : wt a = 1 := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    apply card_eq_one.mpr
    refine ⟨x,?_⟩
    ext y
    rw [mem_singleton,mem_filter]
    exact ⟨fun h => (uniq x hx y h.1 h.2.symm).symm,by rintro rfl; exact ⟨sub hx,rfl⟩⟩
  have wt_sum : (∑ a ∈ H, wt a) = 14 - U.card := by
    have h := sum_sdiff (f := wt) usub
    rw [sum_const_nat one,mul_one] at h
    have eq : ∑ a ∈ D, wt a = 14 := by
      unfold wt
      rw [sum_card_fiberwise_eq_card_filter,filter_eq_self.mpr (fun _ hx => mem_image_of_mem f hx),size]
    rw [eq] at h
    unfold H
    omega
  have counts : H.card + U.card = D.card := card_sdiff_add_card_eq_card usub
  have upper := sum_le_sum (s := H) fun a ha => cap a (mem_sdiff.mp ha).1
  rw [sum_const,Nat.nsmul_eq_mul] at upper
  have two : H.card = 2 := by omega
  obtain ⟨A,B,ne,he⟩ := card_eq_two.mp two
  have heavy : wt A = 3 ∧ wt B = 3 := by
    rw [he,sum_pair ne] at wt_sum
    have := cap A (mem_sdiff.mp (show A ∈ H by simp [he])).1
    have := cap B (mem_sdiff.mp (show B ∈ H by simp [he])).1
    omega
  have ha := (mem_sdiff.mp (show A ∈ H by simp [he])).1
  have hb := (mem_sdiff.mp (show B ∈ H by simp [he])).1
  have thin : (A ∩ B).card ≤ 1 := by
    by_contra! large
    have step (x) (hx : x ∈ P) :
        1 + (if f x = A then 2 else 0) + (if f x = B then 1 else 0) ≤ (A ∩ f x).card := by
      by_cases eq : f x = A
      · simp [eq,ne,(spec _ ha).2]
      by_cases eq' : f x = B
      · rw [ite_eq_right eq, ite_eq_left eq',eq']; exact large
      rw [ite_eq_right eq,ite_eq_right eq']
      exact card_pos.mpr (meet A ha _ (mem_image_of_mem f hx))
    have h := sum_le_sum step
    rw [tot A ha,sum_add_distrib,sum_add_distrib,← card_filter,← sum_filter,sum_const,sum_const,
        Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,size] at h
    unfold wt at heavy
    omega
  obtain ⟨i,hi⟩ := meet A ha B hb
  obtain ⟨ia,ib⟩ := mem_inter.mp hi
  obtain ⟨j,hj,nj⟩ := exists_mem_notMem_of_card_lt_card (show (A ∪ B).card < R.card by
    have := card_union_add_card_inter A B
    rw [(spec _ ha).2,(spec _ hb).2] at this
    have : 0 < (A ∩ B).card := card_pos.mpr ⟨i,hi⟩
    omega)
  obtain ⟨ja,jb⟩ := not_or.mp (mt mem_union.mpr nj)
  let I := P.filter (i ∈ f ·)
  let J := P.filter (j ∈ f ·)
  let W := J \ I
  have wsize : 6 ≤ W.card := by
    have equal : J.card = I.card := (load _ hj).trans (load _ ((spec _ ha).1 ia)).symm
    unfold W
    rw [card_sdiff_comm equal]
    have dj : Disjoint (P.filter (f · = A)) (P.filter (f · = B)) := by
      exact disjoint_left.mpr fun x h g => ne ((mem_filter.mp h).2.symm.trans (mem_filter.mp g).2)
    have h := card_le_card (show P.filter (f · = A) ∪ P.filter (f · = B) ⊆ I \ J by
      intro x hx
      rcases mem_union.mp hx with h|h
      · simp [I,J,(mem_filter.mp h).1,(mem_filter.mp h).2,ia,ja]
      · simp [I,J,(mem_filter.mp h).1,(mem_filter.mp h).2,ib,jb])
    unfold wt at heavy
    rw [card_union_of_disjoint dj,heavy.1,heavy.2] at h
    exact h
  have info (x) (hx : x ∈ W) : x ∈ P ∧ j ∈ f x ∧ i ∉ f x := by
    obtain ⟨h,n⟩ := mem_sdiff.mp hx
    exact ⟨(mem_filter.mp h).1,(mem_filter.mp h).2,fun hi => n (mem_filter.mpr ⟨(mem_filter.mp h).1,hi⟩)⟩
  have inj : Set.InjOn f ↑W := by
    intro x hx y hy e
    obtain ⟨xp,jx,_⟩ := info x hx
    have fu : f x ∈ U := by
      by_contra no
      have h : f x ∈ H := mem_sdiff.mpr ⟨mem_image_of_mem f xp,no⟩
      rw [he,mem_insert,mem_singleton] at h
      rcases h with h|h
      · exact ja (h ▸ jx)
      · exact jb (h ▸ jx)
    obtain ⟨z,hz,eq⟩ := mem_image.mp fu
    exact (uniq z hz x xp eq).symm.trans (uniq z hz y (info y hy).1 (eq.trans e))
  let T := A.erase i ×ˢ B.erase i
  let g : β × β → Finset β := fun p => {j,p.1,p.2}
  have images : W.image f ⊆ T.image g := by
    intro a h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    obtain ⟨xp,jx,ix⟩ := info x hx
    obtain ⟨u,hu⟩ := meet A ha _ (mem_image_of_mem f xp)
    obtain ⟨w,hw⟩ := meet B hb _ (mem_image_of_mem f xp)
    obtain ⟨ua,ux⟩ := mem_inter.mp hu
    obtain ⟨wb,wx⟩ := mem_inter.mp hw
    have ui : u ≠ i := by rintro rfl; exact ix ux
    have wi : w ≠ i := by rintro rfl; exact ix wx
    have uw : u ≠ w := by
      rintro rfl
      exact ui (card_le_one_iff.mp thin (mem_inter.mpr ⟨ua,wb⟩) hi)
    have ju : j ≠ u := by rintro rfl; exact ja ua
    have jw : j ≠ w := by rintro rfl; exact jb wb
    refine mem_image.mpr ⟨(u,w),mem_product.mpr
        ⟨mem_erase.mpr ⟨ui,ua⟩,mem_erase.mpr ⟨wi,wb⟩⟩,?_⟩
    change ({j,u,w} : Finset β) = f x
    refine eq_of_subset_of_card_le (by intro b hb; simp at hb; rcases hb with rfl|rfl|rfl <;> assumption) ?_
    rw [card_insert_of_notMem (by simp [ju,jw]),card_pair_eq_two_iff.mpr uw,(hf _ xp).2]
  have h := (card_le_card images).trans card_image_le
  rw [card_image_of_injOn inj,show T = A.erase i ×ˢ B.erase i from rfl,card_product,card_erase_of_mem ia,
      card_erase_of_mem ib,(spec _ ha).2,(spec _ hb).2] at h
  omega

theorem lower_15_8_3 : LowerBound 15 8 3 13 := by
  intro B hB
  by_contra! small
  have hp := pairs_three (p := 3) hB (by decide)
  have low := point_min (r := 6) hB hp (by decide)
  have mins := many hB low
  have nine : 9 ≤ (minima B).card := by omega
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (minima B).card by omega)
  have exactly (a) (ha : a ∈ minima B) (b) (ne : b ≠ a) : mult B a b = 3 := by
    have h := pair_max hB hp ne
    rw [is_min.mp ha] at h
    exact le_antisymm (by omega) (hp _ _ ne)
  refine balance (univ.erase x) ((minima B).erase x) (rows B x) (rows (rows B x))
    (by simp) (is_min.mp hx) (erase_subset_erase _ (subset_univ _)) ?_ ?_ ?_ ?_ ?_
  · rw [card_erase_of_mem hx]; omega
  · intro y hy z _ same
    exact CoveringDesignStars.unique (by omega) (by omega) low exactly hx
      (mem_erase.mp hy).2 (mem_erase.mp hy).1 same
  · intro y hy
    exact ⟨filter_subset _ _,exactly _ hx _ (mem_erase.mp hy).1⟩
  · intro y hy z hz
    by_cases h : z = y
    · rw [h,inter_self]
      exact card_pos.mp (show 0 < mult B x y by rw [exactly _ hx _ (mem_erase.mp hy).1]; decide)
    rw [intersection]
    exact card_pos.mp (triple hB (mem_erase.mp hy).1 (mem_erase.mpr ⟨h,hz⟩))
  · intro a ha
    have eq : ((univ.erase x).filter (fun y => a ∈ rows (rows B x) y)) = a.erase x := by
      ext y
      simp only [mem_filter,mem_erase,mem_univ,true_and,and_true,mem_rows, (mem_rows.mp ha).1,
        (mem_rows.mp ha).2]
    rw [eq,card_erase_of_mem (mem_rows.mp ha).2,hB.1 a (mem_rows.mp ha).1]

end LeapsInBounds.Proofs.CoveringDesignBalance
