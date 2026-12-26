module

public import LeapsInBounds.Proofs.BookRamsey618.Cases
public import LeapsInBounds.Proofs.BookRamsey618.Regular

@[expose] public section

/-! R(B_6, B_18) <= 49. Split by the largest red degree: below 15 and above 29 by
counting, each of 15..29 by its certificate, split further by the smallest degree for 20. -/

open Finset LeapsInBounds.BookRamsey LeapsInBounds.Proofs.BookRamseyRooted

namespace LeapsInBounds.Proofs.BookRamsey618

theorem upper : UpperBound 6 18 49 := by
  intro G
  classical
  by_contra h
  rw [not_or] at h
  obtain ⟨hr, hb⟩ := h
  obtain ⟨v, -, hv⟩ := exists_max_image (univ : Finset (Fin 49)) (fun x => G.degree x)
    ⟨0, mem_univ _⟩
  obtain ⟨D, hD⟩ : ∃ D, G.degree v = D := ⟨_, rfl⟩
  have hmax : ∀ x, G.degree x ≤ D := fun x => hD ▸ hv x (mem_univ _)
  have hlow := fun u => degree_ge G hr hb hmax u (by norm_num : 1 ≤ 6) (by norm_num : 1 ≤ 18)
  have lo : 15 ≤ D := by
    by_contra c
    exact small_degree (m := 6) G hb hmax v hD (by omega) (by omega)
  have hi : D ≤ 29 := by
    by_contra c
    exact large_degree G hr hb v (by omega) (by norm_num : 1 ≤ 6)
  interval_cases D
  · exact exclD15 G hr hb v hD (fun x _ => by have := hlow x; omega) (fun x _ => hmax x)
  · exact exclD16 G hr hb v hD (fun x _ => by have := hlow x; omega) (fun x _ => hmax x)
  · exact exclD17 G hr hb v hD (fun x _ => by have := hlow x; omega) (fun x _ => hmax x)
  · exact exclD18 G hr hb v hD (fun x _ => by have := hlow x; omega) (fun x _ => hmax x)
  · exact exclD19 G hr hb v hD (fun x _ => by have := hlow x; omega) (fun x _ => hmax x)
  · obtain ⟨w, -, hw⟩ := exists_min_image (univ : Finset (Fin 49)) (fun x => G.degree x)
      ⟨0, mem_univ _⟩
    obtain ⟨e, he⟩ : ∃ e, G.degree w = e := ⟨_, rfl⟩
    have emin : ∀ x, e ≤ G.degree x := fun x => he ▸ hw x (mem_univ _)
    have elo : 10 ≤ e := by have := hlow w; omega
    have ehi : e ≤ 20 := he ▸ hmax w
    interval_cases e
    · exact exclD20_10 G hr hb w he (fun x _ => emin x) (fun x _ => hmax x)
    · exact exclD20_11 G hr hb w he (fun x _ => emin x) (fun x _ => hmax x)
    · exact exclD20_12 G hr hb w he (fun x _ => emin x) (fun x _ => hmax x)
    · exact exclD20_13 G hr hb w he (fun x _ => emin x) (fun x _ => hmax x)
    · exact exclD20_14 G hr hb w he (fun x _ => emin x) (fun x _ => hmax x)
    · exact exclD20_15 G hr hb w he (fun x _ => emin x) (fun x _ => hmax x)
    · exact exclD20_16 G hr hb w he (fun x _ => emin x) (fun x _ => hmax x)
    · exact exclD20_17 G hr hb w he (fun x _ => emin x) (fun x _ => hmax x)
    · exact exclD20_18 G hr hb w he (fun x _ => emin x) (fun x _ => hmax x)
    · exact exclD20_19 G hr hb w he (fun x _ => emin x) (fun x _ => hmax x)
    · exact regular20 G hr hb fun x => le_antisymm (hmax x) (emin x)
  · exact exclD21 G hr hb v hD (fun x _ => by have := hlow x; omega) (fun x _ => hmax x)
  · exact exclD22 G hr hb v hD (fun x _ => by have := hlow x; omega) (fun x _ => hmax x)
  · exact exclD23 G hr hb v hD (fun x _ => by have := hlow x; omega) (fun x _ => hmax x)
  · exact exclD24 G hr hb v hD (fun x _ => by have := hlow x; omega) (fun x _ => hmax x)
  · exact exclD25 G hr hb v hD (fun x _ => by have := hlow x; omega) (fun x _ => hmax x)
  · exact exclD26 G hr hb v hD (fun x _ => by have := hlow x; omega) (fun x _ => hmax x)
  · exact exclD27 G hr hb v hD (fun x _ => by have := hlow x; omega) (fun x _ => hmax x)
  · exact exclD28 G hr hb v hD (fun x _ => by have := hlow x; omega) (fun x _ => hmax x)
  · exact exclD29 G hr hb v hD (fun x _ => by have := hlow x; omega) (fun x _ => hmax x)

end LeapsInBounds.Proofs.BookRamsey618
