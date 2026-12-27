module
public import LeapsInBounds.Proofs.BookRamsey713.Regular
@[expose] public section
open Finset LeapsInBounds.BookRamsey LeapsInBounds.Proofs.BookRamseyClasses
namespace LeapsInBounds.Proofs.BookRamsey713
def NoRoot (d lo hi : ℕ) : Prop :=
  ∀ (G : SimpleGraph (Fin 41)) [DecidableRel G.Adj], ¬ HasBook G 7 → ¬ HasBook Gᶜ 13 →
    ∀ v, G.degree v = d → (∀ x, lo ≤ G.degree x) → (∀ x, G.degree x ≤ hi) → False
def NoLow (w : ℕ) : Prop :=
  ∀ (G : SimpleGraph (Fin 41)) [DecidableRel G.Adj], ¬ HasBook G 7 → ¬ HasBook Gᶜ 13 →
    (∀ x, 17 ≤ G.degree x) → (∀ x, G.degree x ≤ 19) →
    (univ.filter fun x => G.degree x < 19).card = w → False
def NoNear (w : ℕ) : Prop :=
  ∀ (G : SimpleGraph (Fin 41)) [DecidableRel G.Adj], ¬ HasBook G 7 → ¬ HasBook Gᶜ 13 →
    (∀ x, 18 ≤ G.degree x) → (∀ x, G.degree x ≤ 19) →
    (univ.filter fun x => G.degree x < 19).card = w → False
theorem upper_of
    (x14 : NoRoot 14 13 14) (x15 : NoRoot 15 12 15) (x16 : NoRoot 16 11 16)
    (x17 : NoRoot 17 10 17) (x20 : NoRoot 20 8 20) (x21 : NoRoot 21 8 21) (x22 : NoRoot 22 8 22)
    (x23 : NoRoot 23 8 23) (x24 : NoRoot 24 8 24) (x25 : NoRoot 25 8 25) (x26 : NoRoot 26 8 26)
    (a9 : NoRoot 9 9 18) (a10 : NoRoot 10 10 18) (a11 : NoRoot 11 11 18) (a12 : NoRoot 12 12 18)
    (a13 : NoRoot 13 13 18) (a14 : NoRoot 14 14 18) (a15 : NoRoot 15 15 18)
    (a16 : NoRoot 16 16 18) (a17 : NoRoot 17 17 18)
    (b8 : NoRoot 8 8 19) (b9 : NoRoot 9 9 19) (b10 : NoRoot 10 10 19) (b11 : NoRoot 11 11 19)
    (b12 : NoRoot 12 12 19) (b13 : NoRoot 13 13 19) (b14 : NoRoot 14 14 19)
    (b15 : NoRoot 15 15 19) (b16 : NoRoot 16 16 19)
    (low : ∀ w, 1 ≤ w → w ≤ 40 → NoLow w) :
    UpperBound 7 13 41 := by
  intro G
  classical
  by_contra h
  rw [not_or] at h
  obtain ⟨hr, hb⟩ := h
  obtain ⟨v, -, hv⟩ := exists_max_image (univ : Finset (Fin 41)) (fun x => G.degree x)
    ⟨0, mem_univ _⟩
  obtain ⟨u, -, hu⟩ := exists_min_image (univ : Finset (Fin 41)) (fun x => G.degree x)
    ⟨0, mem_univ _⟩
  obtain ⟨D, hD⟩ : ∃ D, G.degree v = D := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, G.degree u = e := ⟨_, rfl⟩
  have hmax : ∀ x, G.degree x ≤ D := fun x => hD ▸ hv x (mem_univ _)
  have hmin : ∀ x, e ≤ G.degree x := fun x => he ▸ hu x (mem_univ _)
  have low' := fun x => degree_ge G hr hb hmax x (by norm_num : 1 ≤ 7) (by norm_num : 1 ≤ 13)
  have lu := low' u
  rw [he] at lu
  have eD : e ≤ D := he ▸ hmax u
  have lo : 14 ≤ D := by
    by_contra c
    exact small_degree (m := 7) G hb hmax v hD (by omega) (by omega)
  have hi : D ≤ 26 := by
    by_contra c
    exact large_degree G hr hb v (by omega) (by norm_num : 1 ≤ 7)
  have top : ∀ d lo', NoRoot d lo' d → D = d → (∀ x, lo' ≤ G.degree x) → False :=
    fun d lo' h e1 e2 => h G hr hb v (hD.trans e1) e2 fun x => e1 ▸ hmax x
  interval_cases D
  · exact top 14 13 x14 rfl fun x => by have := low' x; omega
  · exact top 15 12 x15 rfl fun x => by have := low' x; omega
  · exact top 16 11 x16 rfl fun x => by have := low' x; omega
  · exact top 17 10 x17 rfl fun x => by have := low' x; omega
  · have elo : 9 ≤ e := by omega
    have bot : NoRoot e e 18 → False := fun h => h G hr hb u he hmin hmax
    interval_cases e
    · exact bot a9
    · exact bot a10
    · exact bot a11
    · exact bot a12
    · exact bot a13
    · exact bot a14
    · exact bot a15
    · exact bot a16
    · exact bot a17
    · exact regular18 G hr hb fun x => le_antisymm (hmax x) (hmin x)
  · have elo : 8 ≤ e := by omega
    have bot : NoRoot e e 19 → False := fun h => h G hr hb u he hmin hmax
    have mid : (∀ x, 17 ≤ G.degree x) → (∃ x, G.degree x < 19) → False := by
      intro h17 ⟨y, hy⟩
      refine low _ (card_pos.mpr ⟨y, mem_filter.mpr ⟨mem_univ _, hy⟩⟩) ?_ G hr hb h17 hmax rfl
      have : (univ.filter fun x => G.degree x < 19) ⊆ univ.erase v := by
        intro x hx
        rw [mem_filter] at hx
        refine mem_erase.mpr ⟨fun c => ?_, mem_univ _⟩
        subst c
        omega
      have := card_le_card this
      rwa [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at this
    interval_cases e
    · exact bot b8
    · exact bot b9
    · exact bot b10
    · exact bot b11
    · exact bot b12
    · exact bot b13
    · exact bot b14
    · exact bot b15
    · exact bot b16
    · exact mid hmin ⟨u, by omega⟩
    · exact mid (fun x => by have := hmin x; omega) ⟨u, by omega⟩
    · exact regular19 G fun x => le_antisymm (hmax x) (hmin x)
  · exact top 20 8 x20 rfl fun x => (low' x).2
  · exact top 21 8 x21 rfl fun x => (low' x).2
  · exact top 22 8 x22 rfl fun x => (low' x).2
  · exact top 23 8 x23 rfl fun x => (low' x).2
  · exact top 24 8 x24 rfl fun x => (low' x).2
  · exact top 25 8 x25 rfl fun x => (low' x).2
  · exact top 26 8 x26 rfl fun x => (low' x).2
end LeapsInBounds.Proofs.BookRamsey713
