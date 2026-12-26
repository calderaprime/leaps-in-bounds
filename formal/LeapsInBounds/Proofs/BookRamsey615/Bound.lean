module

public import LeapsInBounds.Proofs.BookRamsey615.Cases
public import LeapsInBounds.Proofs.BookRamsey615.Regular

@[expose] public section

/-! R(B_6, B_15) <= 43. Split by the largest red degree: below 14 and above 26 by
counting, each of 14..26 by its certificate, split further by the smallest degree for 18. -/

open Finset LeapsInBounds.BookRamsey LeapsInBounds.Proofs.BookRamseyRooted

namespace LeapsInBounds.Proofs.BookRamsey615

theorem upper : UpperBound 6 15 43 := by
  intro G
  classical
  by_contra h
  rw [not_or] at h
  obtain ⟨hr, hb⟩ := h
  obtain ⟨v, -, hv⟩ := exists_max_image (univ : Finset (Fin 43)) (fun x => G.degree x)
    ⟨0, mem_univ _⟩
  obtain ⟨D, hD⟩ : ∃ D, G.degree v = D := ⟨_, rfl⟩
  have hmax : ∀ x, G.degree x ≤ D := fun x => hD ▸ hv x (mem_univ _)
  have hlow := fun u => degree_ge G hr hb hmax u (by norm_num : 1 ≤ 6) (by norm_num : 1 ≤ 15)
  have lo : 14 ≤ D := by
    by_contra c
    exact small_degree (m := 6) G hb hmax v hD (by omega) (by omega)
  have hi : D ≤ 26 := by
    by_contra c
    exact large_degree G hr hb v (by omega) (by norm_num : 1 ≤ 6)
  interval_cases D
  · exact exclD14 G hr hb v hD (fun x _ => by have := hlow x; omega) (fun x _ => hmax x)
  · exact exclD15 G hr hb v hD (fun x _ => by have := hlow x; omega) (fun x _ => hmax x)
  · exact exclD16 G hr hb v hD (fun x _ => by have := hlow x; omega) (fun x _ => hmax x)
  · exact exclD17 G hr hb v hD (fun x _ => by have := hlow x; omega) (fun x _ => hmax x)
  · obtain ⟨w, -, hw⟩ := exists_min_image (univ : Finset (Fin 43)) (fun x => G.degree x)
      ⟨0, mem_univ _⟩
    obtain ⟨e, he⟩ : ∃ e, G.degree w = e := ⟨_, rfl⟩
    have emin : ∀ x, e ≤ G.degree x := fun x => he ▸ hw x (mem_univ _)
    have elo : 9 ≤ e := by have := hlow w; omega
    have ehi : e ≤ 18 := he ▸ hmax w
    interval_cases e
    · exact exclD18_9 G hr hb w he (fun x _ => emin x) (fun x _ => hmax x)
    · exact exclD18_10 G hr hb w he (fun x _ => emin x) (fun x _ => hmax x)
    · exact exclD18_11 G hr hb w he (fun x _ => emin x) (fun x _ => hmax x)
    · exact exclD18_12 G hr hb w he (fun x _ => emin x) (fun x _ => hmax x)
    · exact exclD18_13 G hr hb w he (fun x _ => emin x) (fun x _ => hmax x)
    · exact exclD18_14 G hr hb w he (fun x _ => emin x) (fun x _ => hmax x)
    · exact exclD18_15 G hr hb w he (fun x _ => emin x) (fun x _ => hmax x)
    · exact exclD18_16 G hr hb w he (fun x _ => emin x) (fun x _ => hmax x)
    · exact exclD18_17 G hr hb w he (fun x _ => emin x) (fun x _ => hmax x)
    · exact regular18 G hr hb fun x => le_antisymm (hmax x) (emin x)
  · exact exclD19 G hr hb v hD (fun x _ => by have := hlow x; omega) (fun x _ => hmax x)
  · exact exclD20 G hr hb v hD (fun x _ => by have := hlow x; omega) (fun x _ => hmax x)
  · exact exclD21 G hr hb v hD (fun x _ => by have := hlow x; omega) (fun x _ => hmax x)
  · exact exclD22 G hr hb v hD (fun x _ => by have := hlow x; omega) (fun x _ => hmax x)
  · exact exclD23 G hr hb v hD (fun x _ => by have := hlow x; omega) (fun x _ => hmax x)
  · exact exclD24 G hr hb v hD (fun x _ => by have := hlow x; omega) (fun x _ => hmax x)
  · exact exclD25 G hr hb v hD (fun x _ => by have := hlow x; omega) (fun x _ => hmax x)
  · exact exclD26 G hr hb v hD (fun x _ => by have := hlow x; omega) (fun x _ => hmax x)

end LeapsInBounds.Proofs.BookRamsey615
