module

public import LeapsInBounds.Proofs.BookRamsey617.Cases

@[expose] public section

/-! R(B_6, B_17) <= 47. Split by the largest red degree: below 15 and above 28 by
counting, each of 15..28 by its certificate. -/

open Finset LeapsInBounds.BookRamsey LeapsInBounds.Proofs.BookRamseyRooted

namespace LeapsInBounds.Proofs.BookRamsey617

theorem upper : UpperBound 6 17 47 := by
  intro G
  classical
  by_contra h
  rw [not_or] at h
  obtain ⟨hr, hb⟩ := h
  obtain ⟨v, -, hv⟩ := exists_max_image (univ : Finset (Fin 47)) (fun x => G.degree x)
    ⟨0, mem_univ _⟩
  obtain ⟨D, hD⟩ : ∃ D, G.degree v = D := ⟨_, rfl⟩
  have hmax : ∀ x, G.degree x ≤ D := fun x => hD ▸ hv x (mem_univ _)
  have hlow := fun u => degree_ge G hr hb hmax u (by norm_num : 1 ≤ 6) (by norm_num : 1 ≤ 17)
  have lo : 15 ≤ D := by
    by_contra c
    exact small_degree (m := 6) G hb hmax v hD (by omega) (by omega)
  have hi : D ≤ 28 := by
    by_contra c
    exact large_degree G hr hb v (by omega) (by norm_num : 1 ≤ 6)
  interval_cases D
  · exact exclD15 G hr hb v hD (fun x _ => by have := hlow x; omega) (fun x _ => hmax x)
  · exact exclD16 G hr hb v hD (fun x _ => by have := hlow x; omega) (fun x _ => hmax x)
  · exact exclD17 G hr hb v hD (fun x _ => by have := hlow x; omega) (fun x _ => hmax x)
  · exact exclD18 G hr hb v hD (fun x _ => by have := hlow x; omega) (fun x _ => hmax x)
  · exact exclD19 G hr hb v hD (fun x _ => by have := hlow x; omega) (fun x _ => hmax x)
  · exact exclD20 G hr hb v hD (fun x _ => by have := hlow x; omega) (fun x _ => hmax x)
  · exact exclD21 G hr hb v hD (fun x _ => by have := hlow x; omega) (fun x _ => hmax x)
  · exact exclD22 G hr hb v hD (fun x _ => by have := hlow x; omega) (fun x _ => hmax x)
  · exact exclD23 G hr hb v hD (fun x _ => by have := hlow x; omega) (fun x _ => hmax x)
  · exact exclD24 G hr hb v hD (fun x _ => by have := hlow x; omega) (fun x _ => hmax x)
  · exact exclD25 G hr hb v hD (fun x _ => by have := hlow x; omega) (fun x _ => hmax x)
  · exact exclD26 G hr hb v hD (fun x _ => by have := hlow x; omega) (fun x _ => hmax x)
  · exact exclD27 G hr hb v hD (fun x _ => by have := hlow x; omega) (fun x _ => hmax x)
  · exact exclD28 G hr hb v hD (fun x _ => by have := hlow x; omega) (fun x _ => hmax x)

end LeapsInBounds.Proofs.BookRamsey617
