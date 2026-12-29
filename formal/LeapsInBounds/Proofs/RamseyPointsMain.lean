import LeapsInBounds.Proofs.RamseyPointsItems

/-!
# An accepted certificate proves the bound
-/

namespace LeapsInBounds.Proofs.RamseyPoints

open Finset LeapsInBounds.Proofs.RamseyCounting

/-- The value of a certificate on a coloring of the tuple. -/
def patVal {r b : ℕ} (k : Fin r → ℕ) (n : ℕ) (U : (Fin r → ℕ) → ℕ) (l : List Block)
    (x : Fin (b + 2) → Fin (b + 2) → Fin r) : ℤ :=
  let z : List (Fin (b + 2)) := lst (Fin.init (Fin.init (id : Fin (b + 2) → Fin (b + 2))))
  certVal r b k n U (root r (num x) z) (patt r (num x) z (Fin.last b).castSucc)
    (patt r (num x) z (Fin.last (b + 1))) l

lemma lst_map {α β : Type} (f : α → β) : ∀ {n : ℕ} (q : Fin n → α), (lst q).map f = lst (f ∘ q)
  | 0, _ => rfl
  | n + 1, q => by
    rw [lst, List.map_cons, lst_map f, lst]
    rfl

lemma patVal_pat {V : Type} {r b : ℕ} {k : Fin r → ℕ} {n : ℕ} {U : (Fin r → ℕ) → ℕ} {l : List Block}
    (col : V → V → Fin r) (q : Fin (b + 2) → V) :
    patVal k n U l (pat col q) = certVal r b k n U (root r (num col) (lst (Fin.init (Fin.init q))))
      (patt r (num col) (lst (Fin.init (Fin.init q))) (q (Fin.last b).castSucc))
      (patt r (num col) (lst (Fin.init (Fin.init q))) (q (Fin.last (b + 1)))) l := by
  have e : lst (Fin.init (Fin.init q)) = (lst (Fin.init (Fin.init
      (id : Fin (b + 2) → Fin (b + 2))))).map q := by
    rw [lst_map]
    rfl
  rw [e, root_map, patt_map, patt_map]
  rfl

theorem points_good {r b J mask : ℕ} (hr : 0 < r) {cs reps : List ℕ} {k : Fin r → ℕ} {n : ℕ}
    {U : (Fin r → ℕ) → ℕ} {l : List Block} (hU : ∀ k', U k' ≠ 0 → Bound k' (U k'))
    (hJ : J = (lists (b + 2) (b + 2)).length)
    (hcs : cs = (List.range (tri (b + 2) + 1)).map (unit r b)) (cov : Cov r (b + 2) reps)
    (hsmall : r ^ b * r ^ b * r ^ tri b ≤ 2 ^ 16)
    (h : check r b J cs reps k n U mask l = true) : Bound k n := by
  rw [check, withTab_eq, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.all_eq_true] at h
  obtain ⟨⟨hb, hl⟩, hreps⟩ := h
  intro V _ col sym S₀ hS₀
  obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq hS₀
  by_contra none
  have free : Free col S k := fun c T hT ht hm => none ⟨c, T, hT.trans hS, ht, hm⟩
  refine absurd_of_points sym free (N := b + 2) (by omega) (patVal k n U l) ?_ ?_
  · simp only [patVal_pat]
    rw [sum_tuples_two (S := S) (b := b) fun z u w => certVal r b k n U (root r (num col) (lst z))
      (patt r (num col) (lst z) u) (patt r (num col) (lst z) w) l]
    refine sum_nonneg fun z hz => cert_nonneg sym free hcard (by omega) hU hz l fun B hB => ?_
    have := hl B hB
    simp only [Block.ok, Bool.and_eq_true] at this
    exact this.1.1.2
  · intro x xsym ha
    -- an order with a representative code
    have hnod : (lst (id : Fin (b + 2) → Fin (b + 2))).Nodup := by
      have : ∀ {n : ℕ} (q : Fin n → Fin (b + 2)), Function.Injective q → (lst q).Nodup := by
        intro n
        induction n with
        | zero => intro _ _; exact List.nodup_nil
        | succ n ih =>
          intro q hq
          refine List.nodup_cons.2 ⟨fun h => ?_, ih _ fun i j e => Fin.castSucc_injective _ (hq e)⟩
          obtain ⟨i, hi⟩ := mem_lst.1 h
          exact absurd (hq hi) (Fin.castSucc_lt_last i).ne
      exact this _ Function.injective_id
    obtain ⟨l', hp, hm⟩ := cov (num x) (num_lt x) (fun a c => by rw [num, xsym]; rfl)
      (lst (id : Fin (b + 2) → Fin (b + 2))) hnod (length_lst _)
    have hlen : l'.length = b + 2 := by rw [hp.length_eq, length_lst]
    have hnod' : l'.Nodup := hp.nodup_iff.2 hnod
    let d : Fin (b + 2) := 0
    let τ : Fin (b + 2) → Fin (b + 2) := fun i => at' d l' i
    have hτ : τ ∈ tuples (univ : Finset (Fin (b + 2))) (b + 2) := by
      refine mem_tuples.2 ⟨fun _ => mem_univ _, fun i j e => ?_⟩
      have h1 := map_at' d l'
      have h2 : ((List.range l'.length).map (at' d l')).Nodup := h1.nodup_iff.2 hnod'
      have := List.inj_on_of_nodup_map h2 (List.mem_range.2 (by rw [hlen]; exact i.isLt))
        (List.mem_range.2 (by rw [hlen]; exact j.isLt)) e
      exact Fin.ext this
    set m := root r (num x) l' with hmdef
    have hcol : ∀ i j : Fin (b + 2), i ≠ j → colOf r m i j = num x (τ i) (τ j) := fun i j hij =>
      colOf_eq (num_lt x) (fun a c => by rw [num, xsym]; rfl) d (fun e => hij (Fin.ext e))
        (by rw [hlen]; exact i.isLt) (by rw [hlen]; exact j.isLt)
    have hdig : ∀ i j, colOf r m i j < r := fun i j => by
      unfold colOf digit
      split_ifs <;> exact Nat.mod_lt _ hr
    -- the sum at `x` is the sum at the code
    have hsum : ∑ q ∈ tuples (univ : Finset (Fin (b + 2))) (b + 2), patVal k n U l (pat x q) =
        ∑ q ∈ tuples (univ : Finset (Fin (b + 2))) (b + 2), patVal k n U l (pat x (τ ∘ q)) :=
      (sum_precomp hτ fun q => patVal k n U l (pat x q)).symm
    let F : ℕ → ℕ := lookFast r b mask (l.map fun B => (B.ρ, B.num r b k n U))
    have hval : ∀ q ∈ tuples (univ : Finset (Fin (b + 2))) (b + 2),
        patVal k n U l (pat x (τ ∘ q)) =
          (F (idx r b (colOf r m) ((lst q).map Fin.val)) : ℤ) - 2 ^ 127 := by
      intro q hq
      have hinj := (mem_tuples.1 hq).2
      have hR : 0 < r ^ b := by positivity
      let y : Fin (b + 2) → Fin (b + 2) → Fin r := fun i j => ⟨colOf r m i j, hdig i j⟩
      have hyx : ∀ i j : Fin (b + 2), i ≠ j → num y i j = num x (τ i) (τ j) := hcol
      have e0 : (lst q).map Fin.val = (q (Fin.last (b + 1))).val :: (q (Fin.last b).castSucc).val ::
          (lst (Fin.init (Fin.init q))).map Fin.val := rfl
      have hz : ∀ i, i ∈ lst (Fin.init (Fin.init q)) → ∃ j : Fin b, q j.castSucc.castSucc = i :=
        fun i hi => mem_lst.1 hi
      have hzn : (lst (Fin.init (Fin.init q))).Nodup := by
        have : (lst q).Nodup := by
          have e : lst q = (lst (id : Fin (b + 2) → Fin (b + 2))).map q := by
            rw [lst_map]
            rfl
          rw [e]
          exact hnod.map hinj
        exact (List.nodup_cons.1 (List.nodup_cons.1 this).2).2
      have hp1 : ∀ (v : Fin (b + 2)), (∀ j : Fin b, q j.castSucc.castSucc ≠ v) →
          patt r (colOf r m) ((lst (Fin.init (Fin.init q))).map Fin.val) v.val =
            patt r (num x) (lst (Fin.init (Fin.init (τ ∘ q)))) (τ v) := by
        intro v hv
        rw [patt_map Fin.val (colOf r m) v,
          show lst (Fin.init (Fin.init (τ ∘ q))) = (lst (Fin.init (Fin.init q))).map τ by
            rw [lst_map]; rfl, patt_map τ (num x) v]
        refine patt_congr fun i hi => ?_
        obtain ⟨j, hj⟩ := hz i hi
        exact hcol i v fun e => hv j (hj.trans e)
      have hr1 : root r (colOf r m) ((lst (Fin.init (Fin.init q))).map Fin.val) =
          root r (num x) (lst (Fin.init (Fin.init (τ ∘ q)))) := by
        rw [root_map Fin.val (colOf r m),
          show lst (Fin.init (Fin.init (τ ∘ q))) = (lst (Fin.init (Fin.init q))).map τ by
            rw [lst_map]; rfl, root_map τ (num x)]
        exact root_congr hzn fun i _ j _ hij => hcol i j hij
      have hu := hp1 (q (Fin.last b).castSucc) fun j e => by
        have := hinj e
        exact absurd (Fin.castSucc_injective _ this) (Fin.castSucc_lt_last j).ne
      have hw := hp1 (q (Fin.last (b + 1))) fun j e =>
        absurd (hinj e) (Fin.castSucc_lt_last _).ne
      rw [patVal_pat, e0]
      simp only [idx, F]
      rw [lookFast_val hr hl, hu, hw, hr1]
      have b1 := patt_lt (num_lt x) ((τ ∘ q) (Fin.last b).castSucc) (lst (Fin.init (Fin.init (τ ∘ q))))
      have b2 := patt_lt (num_lt x) ((τ ∘ q) (Fin.last (b + 1))) (lst (Fin.init (Fin.init (τ ∘ q))))
      rw [length_lst] at b1 b2
      simp only [Function.comp_apply] at b1 b2 ⊢
      set p1 := patt r (num x) (lst (Fin.init (Fin.init (τ ∘ q)))) (τ (q (Fin.last b).castSucc))
      set p2 := patt r (num x) (lst (Fin.init (Fin.init (τ ∘ q)))) (τ (q (Fin.last (b + 1))))
      set ρ := root r (num x) (lst (Fin.init (Fin.init (τ ∘ q))))
      have b3 : p1 + r ^ b * p2 < r ^ b * r ^ b := by
        calc _ < r ^ b * (p2 + 1) := by rw [mul_add, mul_one]; omega
          _ ≤ _ := Nat.mul_le_mul_left _ b2
      rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt b3, zero_add,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b3, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt b1, Nat.add_mul_div_left _ _ hR, Nat.div_eq_of_lt b1, zero_add]
      ring
    rw [hsum, sum_congr rfl hval, sum_sub_distrib]
    -- evaluation by packed indices
    have hrun := sum_run (N := b + 2) (b + 2) fun L => F (idx r b (colOf r m) L)
    have hone := sum_run (N := b + 2) (b + 2) fun _ => 1
    rw [hrun, run_eq]
    have hcount : ∑ _q ∈ tuples (univ : Finset (Fin (b + 2))) (b + 2), (2 : ℤ) ^ 127 = 2 ^ 127 * J := by
      rw [run_eq] at hone
      simp only [Nat.cast_one, List.map_const', List.sum_replicate, smul_eq_mul, mul_one] at hone
      rw [← mul_one ((2 : ℤ) ^ 127), ← mul_sum, hone, hJ, mul_one]
    rw [hcount]
    have hf := hreps m hm
    have hfb : forbidden r (b + 2) k m = false :=
      not_forbidden (x := fun i j => x (τ i) (τ j)) (fun i j => xsym _ _)
        (fun c T hT hc => ha c (T.image τ)
          ((card_image_of_injective _ (mem_tuples.1 hτ).2).trans hT) fun i hi j hj hij => by
            obtain ⟨i', hi', rfl⟩ := mem_image.1 hi
            obtain ⟨j', hj', rfl⟩ := mem_image.1 hj
            exact hc i' hi' j' hj' fun e => hij (congrArg τ e))
        fun i j hij => hcol i j hij
    rw [hfb, Bool.or_false, force_eq, Nat.blt_eq] at hf
    have hV : comb r m cs 0 = pack ((lists (b + 2) (b + 2)).map (idx r b (colOf r m))) := by
      rw [hcs, List.range_eq_range', comb_eq]
      refine congrArg pack (List.map_congr_left fun L hL => ?_)
      refine idx_congr (P := fun i => i < b + 2) (fun i j hi hj => ?_) (lists_lt hL)
      rw [part, colOf_eno]
      exact ite_eq_left_iff.2 fun h => absurd ⟨Nat.zero_le _, by have := eno_lt hi hj; omega⟩ h
    have htot : total r b J mask (l.map fun B => (B.ρ, B.num r b k n U)) (comb r m cs 0) =
        ((lists (b + 2) (b + 2)).map fun L => F (idx r b (colOf r m) L)).sum := by
      rw [total, hV, hJ]
      simp only [force_eq]
      have := pack_shift ((lists (b + 2) (b + 2)).map (idx r b (colOf r m))) (fun a ha => by
        obtain ⟨L, hL, rfl⟩ := List.mem_map.1 ha
        exact (idx_lt hdig (length_lists_mem hL)).trans_le hsmall) F
      rw [List.length_map, List.map_map] at this
      exact this
    rw [htot] at hf
    have : ((((lists (b + 2) (b + 2)).map fun L => F (idx r b (colOf r m) L)).sum : ℕ) : ℤ) <
        2 ^ 127 * J := by exact_mod_cast hf
    linarith

end LeapsInBounds.Proofs.RamseyPoints
