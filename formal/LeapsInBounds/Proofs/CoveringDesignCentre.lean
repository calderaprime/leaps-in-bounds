module

public import LeapsInBounds.Proofs.CoveringDesignSmall

/-!
# Counting triples across one block

The common-block argument adapts CoveringDesignFive.centre from PR #621.
In a point link with four blocks, a triangle of pairwise full unions is
impossible when 3k < 2v + 1, since all the blocks also share the point.
-/
@[expose] public section
namespace LeapsInBounds.Proofs.CoveringDesignCentre
open Finset LeapsInBounds.CoveringDesign CoveringDesignCounts CoveringDesignLinks
open CoveringDesignSmall CoveringDesignLift
variable {v k : ℕ} {B : Finset (Finset (Fin v))}

private theorem link (h : IsCovering v k 3 B) (hv : 3 ≤ v) (x : Fin v) :
    IsCovering v k 2 (rows B x) := by
  refine ⟨fun a ha => h.1 a (mem_rows.mp ha).1, ?_⟩
  intro T ht
  obtain ⟨U,hu,_,sz⟩ := exists_subsuperset_card_eq (subset_univ (insert x T))
    (show (insert x T).card ≤ 3 by have := card_insert_le x T; omega)
    (by simpa using hv)
  obtain ⟨a,ha,hs⟩ := h.2 U sz
  exact ⟨a,mem_rows.mpr ⟨ha,hs (hu (mem_insert_self _ _))⟩,
    (subset_insert _ _).trans (hu.trans hs)⟩

private theorem common (h : IsCovering v k 2 B) (hv : 3 ≤ v)
    (gap : 3*k < 2*v+1) (x : Fin v) (all : ∀ a ∈ B, x ∈ a) :
    ∃ a ∈ B, ∀ y, deg B y = 2 → y ∈ a := by
  by_contra no
  have outside (a) (ha : a ∈ B) : ∃ y, y ∉ a ∧ deg B y = 2 := by
    by_contra! no'
    exact no ⟨a,ha,fun y hy => by by_contra hya; exact no' y hya hy⟩
  have two : 2 ≤ v := by omega
  obtain ⟨u,_,_,su⟩ := exists_subsuperset_card_eq (empty_subset (univ : Finset (Fin v)))
    (show (∅ : Finset (Fin v)).card ≤ 2 by simp) (by simpa using two)
  obtain ⟨d,hd,_⟩ := h.2 u su
  obtain ⟨w,_,hw⟩ := outside d hd
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp (show 1 < (rows B w).card by change 1 < deg B w; omega)
  obtain ⟨haB,hwa⟩ := mem_rows.mp ha
  obtain ⟨hbB,hwb⟩ := mem_rows.mp hb
  have ab := CoveringDesignFive.full_union h two hw haB hbB hwa hwb ne
  obtain ⟨y,nya,hy⟩ := outside a haB
  obtain ⟨z,nzb,hz⟩ := outside b hbB
  have yb := (mem_union.mp (show y ∈ a ∪ b by rw [ab]; simp)).resolve_left nya
  have za := (mem_union.mp (show z ∈ a ∪ b by rw [ab]; simp)).resolve_right nzb
  obtain ⟨c,hc,hs⟩ := h.2 {y,z} (card_pair_eq_two_iff.mpr (by rintro rfl; contradiction))
  have yc := hs (show y ∈ ({y,z} : Finset _) by simp)
  have zc := hs (show z ∈ ({y,z} : Finset _) by simp)
  have bc := CoveringDesignFive.full_union h two hy hbB hc yb yc (fun e => nzb (e.symm ▸ zc))
  have ac := CoveringDesignFive.full_union h two hz haB hc za zc (fun e => nya (e.symm ▸ yc))
  have cover : (a ∩ b) ∪ c = univ := by rw [inter_union_distrib_right,ac,bc,inter_self]
  have e := card_union_add_card_inter a b
  have f := card_union_add_card_inter (a ∩ b) c
  have g : 0 < ((a ∩ b) ∩ c).card := card_pos.mpr ⟨x,mem_inter.mpr
    ⟨mem_inter.mpr ⟨all a haB,all b hbB⟩,all c hc⟩⟩
  rw [ab,card_univ,Fintype.card_fin,h.1 a haB,h.1 b hbB] at e
  rw [cover,card_univ,Fintype.card_fin,h.1 c hc] at f
  omega

/-- Pick a central block A. Every other block on x contains the entire
complement of A. -/
private theorem centre {r : ℕ} (h : IsCovering v k 3 B) (hv : 3 ≤ v)
    (hp : Pairs B 2) (x) (hx : deg B x = r)
    (spec : r = 3 ∨ (r = 4 ∧ 3*k < 2*v+1)) :
    ∃ a ∈ rows B x, ∀ y, y ∉ a → ∀ b ∈ (rows B x).erase a, y ∈ b := by
  have pick : ∃ a ∈ rows B x, ∀ y, y ∉ a → r-1 ≤ mult B x y := by
    rcases spec with rfl|⟨rfl,gap⟩
    · obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (rows B x).card by change 0 < deg B x; omega)
      exact ⟨a,ha,fun y hy => hp x y (by rintro rfl; exact hy (mem_rows.mp ha).2)⟩
    obtain ⟨a,ha,m⟩ := common (link h hv x) hv gap x (fun _ hb => (mem_rows.mp hb).2)
    refine ⟨a,ha,?_⟩
    intro y hy
    have n : mult B x y ≠ 2 := fun e => hy (m y e)
    have := hp x y (by rintro rfl; exact hy (mem_rows.mp ha).2)
    omega
  obtain ⟨a,ha,p⟩ := pick
  refine ⟨a,ha,?_⟩
  intro y hy b hb
  have eq : rows (rows B x) y = (rows B x).erase a := by
    apply eq_of_subset_of_card_le
    · intro c hc
      obtain ⟨h',yc⟩ := mem_rows.mp hc
      exact mem_erase.mpr ⟨fun e => hy (e ▸ yc),h'⟩
    rw [card_erase_of_mem ha,show (rows B x).card = r from hx]
    exact p y hy
  rw [← eq] at hb
  exact (mem_rows.mp hb).2

private theorem pay_total (Q : Finset (Finset (Fin v))) (M Y : Finset (Fin v))
    (sz : ∀ b ∈ Q, (Y ∩ b).card + (M ∩ b).card = k) :
    ∑ y ∈ Y, ∑ b ∈ rows Q y, pay k M b ≤ Q.card * 60 := by
  unfold rows
  simp_rw [sum_filter]
  rw [sum_comm, ← sum_const_nat (s := Q) (f := fun _ => 60) (m := 60) (by intros; rfl)]
  refine sum_le_sum fun b hb => ?_
  rw [← sum_filter, sum_const, Nat.nsmul_eq_mul, filter_mem_eq_inter]
  unfold pay
  rw [show k - (M ∩ b).card = (Y ∩ b).card from by have := sz b hb; omega,mul_comm]
  exact Nat.div_mul_le_self _ _

/-- A general way to convert a lower bound on the cost of completing a
point link into a bound for the entire covering. -/
theorem from_cost {b r : ℕ} (w : ℕ) (hv : 3 ≤ v)
    (point : (r-1)*(k-1) < (v-1)*2) (pair : k-2 < v-2)
    (small : b*k < v*(r+1)) (spec : r = 3 ∨ (r = 4 ∧ 3*k < 2*v+1))
    (localBound : ∀ (M : Finset (Fin v)) (P Z : Finset (Finset (Fin v))),
      M.card = k-1 → P.card = r-1 → Z.card ≤ b-r →
      Z.card + (r-1) + (v-1)*r ≤ b*k →
      (∀ a ∈ P, (M ∩ a).card + (v-k) + 1 = k) →
      (∀ z ∈ M, 1 ≤ deg P z) → Covers M P Z → w ≤ ∑ c ∈ Z, pay k M c)
    (test : (b-r)*60 < (v-k)*w) : LowerBound v k 3 (b+1) := by
  intro B h
  by_contra! bad
  have sb : B.card ≤ b := by omega
  have hp := pairs_three (p := 2) h (by simpa using pair)
  have low := point_min h hp point
  obtain ⟨x,hx⟩ : ∃ x, deg B x = r := by
    by_contra! no
    have g := sum_le_sum (s := univ) (fun z _ => show r+1 ≤ deg B z by
      have := low z; have := no z; omega)
    rw [sum_const,Nat.nsmul_eq_mul,card_univ,Fintype.card_fin,total h] at g
    exact small.not_ge (g.trans (Nat.mul_le_mul_right k sb))
  obtain ⟨a,ha,cen⟩ := centre h hv hp x hx spec
  obtain ⟨haB,hxa⟩ := mem_rows.mp ha
  let M := a.erase x
  let Y := univ \ a
  let P := (rows B x).erase a
  let Q := B \ rows B x
  have ma : M.card = k-1 := by unfold M; rw [card_erase_of_mem hxa,h.1 a haB]
  have ya : Y.card = v-k := by
    unfold Y; rw [card_sdiff_of_subset (subset_univ a),card_univ,Fintype.card_fin,h.1 a haB]
  have pr : P.card = r-1 := by unfold P; rw [card_erase_of_mem ha]; exact congrArg (·-1) hx
  have qr : Q.card ≤ b-r := by
    unfold Q; rw [card_sdiff_of_subset (show rows B x ⊆ B from filter_subset _ _)]
    change B.card - deg B x ≤ b-r; omega
  have splitRow (c : Finset (Fin v)) :
      (Y ∩ c).card + (a ∩ c).card = c.card := by
    rw [show Y ∩ c = c \ a by ext; simp [Y,and_comm], inter_comm a c]
    exact card_sdiff_add_card_inter c a
  have part (c) (hc : c ∈ Q) : (Y ∩ c).card + (M ∩ c).card = k := by
    obtain ⟨hcb,no⟩ := mem_sdiff.mp hc
    have nx : x ∉ c := fun h' => no (mem_rows.mpr ⟨hcb,h'⟩)
    have eq : M ∩ c = a ∩ c := by
      ext z
      by_cases hz : z = x
      · simp [hz,nx]
      simp [M,hz]
    rw [eq,splitRow,h.1 c hcb]
  have col (c) (hc : c ∈ P) : (M ∩ c).card + (v-k) + 1 = k := by
    obtain ⟨hcb,hxc⟩ := mem_rows.mp (mem_erase.mp hc).2
    have sub : Y ⊆ c := fun y hy => cen y (mem_sdiff.mp hy).2 c hc
    have t := splitRow c
    rw [inter_eq_left.mpr sub,ya,h.1 c hcb] at t
    rw [show M ∩ c = (a ∩ c).erase x by ext; simp [M],
      card_erase_of_mem (mem_inter.mpr ⟨hxa,hxc⟩)]
    have : 0 < (a ∩ c).card := card_pos.mpr ⟨x,mem_inter.mpr ⟨hxa,hxc⟩⟩
    omega
  have positive (z) (hz : z ∈ M) : 1 ≤ deg P z := by
    have e : rows P z = (rows (rows B x) z).erase a := by ext; simp [P,and_assoc]
    unfold deg
    rw [e,card_erase_of_mem (mem_rows.mpr ⟨ha,(mem_erase.mp hz).2⟩)]
    have l := hp x z (mem_erase.mp hz).1
    unfold mult deg at l
    omega
  have forY (y) (hy : y ∈ Y) : w ≤ ∑ c ∈ rows Q y, pay k M c := by
    have ny := (mem_sdiff.mp hy).2
    apply localBound M P _ ma pr ((card_le_card (filter_subset _ _)).trans qr) _ col positive
    · intro z hz u hu ne
      have yz : z ≠ y := by rintro rfl; exact ny (mem_erase.mp hz).2
      have yu : u ≠ y := by rintro rfl; exact ny (mem_erase.mp hu).2
      obtain ⟨c,hc,s⟩ := h.2 (insert y {z,u}) (by
        rw [card_insert_of_notMem (by simp [yz.symm,yu.symm]),card_pair_eq_two_iff.mpr ne])
      have yc := s (show y ∈ insert y ({z,u} : Finset _) by simp)
      refine ⟨c,?_,s (by simp),s (by simp)⟩
      by_cases hxc : x ∈ c
      · exact mem_union_left _ (mem_erase.mpr ⟨by rintro rfl; contradiction,
          mem_rows.mpr ⟨hc,hxc⟩⟩)
      exact mem_union_right _ (mem_rows.mpr ⟨mem_sdiff.mpr
        ⟨hc,fun e => hxc (mem_rows.mp e).2⟩,yc⟩)
    · have sub : P ⊆ rows B y := fun c hc => mem_rows.mpr
        ⟨(mem_rows.mp (mem_erase.mp hc).2).1,cen y ny c hc⟩
      have eq : rows Q y = rows B y \ P := by
        ext c
        by_cases e : c = a
        · simp [e,ny]
        simp [P,Q,e]
        tauto
      change (rows Q y).card + (r-1) + (v-1)*r ≤ b*k
      rw [eq,card_sdiff_of_subset sub, ← pr, Nat.sub_add_cancel (card_le_card sub)]
      exact (point_max h low y).trans (Nat.mul_le_mul_right k sb)
  have fin := (sum_le_sum forY).trans (pay_total Q M Y part)
  rw [sum_const,Nat.nsmul_eq_mul,ya] at fin
  exact test.not_ge (fin.trans (Nat.mul_le_mul_right 60 qr))

private theorem sum_on_M {M : Finset (Fin v)} {P : Finset (Finset (Fin v))}
    {j : ℕ} (bound : ∀ a ∈ P, (M ∩ a).card = j) :
    ∑ z ∈ M, deg P z = P.card * j := by rw [sum_deg,sum_const_nat bound]

private theorem six_uniform {M : Finset (Fin v)} {P : Finset (Finset (Fin v))}
    (sz : M.card = 6) (low : ∀ z ∈ M, 1 ≤ deg P z) (tot : ∑ z ∈ M, deg P z = 6) :
    ∀ z ∈ M, deg P z = 1 := by
  intro z hz
  have h := point_upper low hz
  rw [tot,sz] at h
  have := low z hz
  omega

theorem lower_9_6_3 : LowerBound 9 6 3 7 := by
  refine from_cost (r := 4) 60 (by decide) (by decide) (by decide)
    (by decide) (by decide) ?_ (by decide)
  intro M P Z n pr _ hi col pos cov
  have thin (a) (ha : a ∈ P) : (M ∩ a).card = 2 := by have := col a ha; omega
  apply five_cost cov n (fun a ha => (thin a ha).le) _ (by omega)
  intro z hz
  have h := point_upper pos hz
  rw [sum_on_M thin,pr,n] at h
  omega

theorem lower_10_7_3 : LowerBound 10 7 3 6 := by
  refine from_cost (r := 3) 46 (by decide) (by decide) (by decide)
    (by decide) (by decide) ?_ (by decide)
  intro M P Z n pr cap _ col pos cov
  have thin (a) (ha : a ∈ P) : (M ∩ a).card = 3 := by have := col a ha; omega
  exact six_cost cov n (fun a ha => (thin a ha).le)
    (six_uniform n pos (by rw [sum_on_M thin,pr])) (.inl cap)

theorem lower_11_7_3 : LowerBound 11 7 3 8 := by
  refine from_cost (r := 4) 46 (by decide) (by decide) (by decide)
    (by decide) (by decide) ?_ (by decide)
  intro M P Z n pr cap _ col pos cov
  have thin (a) (ha : a ∈ P) : (M ∩ a).card = 2 := by have := col a ha; omega
  refine six_cost cov n (fun a ha => (thin a ha).le.trans (by decide))
    (six_uniform n pos (by rw [sum_on_M thin,pr])) ?_
  exact or_iff_not_imp_left.mpr fun h => ⟨by omega,fun a ha => (thin a ha).le⟩

theorem lower_10_7_4 : LowerBound 10 7 4 10 := pointDeletion lower_9_6_3
theorem lower_11_8_4 : LowerBound 11 8 4 9 := pointDeletion lower_10_7_3
theorem lower_12_8_4 : LowerBound 12 8 4 12 := pointDeletion lower_11_7_3

end LeapsInBounds.Proofs.CoveringDesignCentre
