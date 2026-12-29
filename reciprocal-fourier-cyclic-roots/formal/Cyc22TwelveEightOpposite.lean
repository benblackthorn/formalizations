module

public import Cyc22TwelveEightCosets

/-! Both column parities occur because the true repeated row key consumes one unit of Fits. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve.Eight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {U V : Shore} {X : Keys} {t h : F}

theorem Frame.not_hole (fr : Frame U V X t h) {x : F}
    (hx : x ∈ keys V 0 ∨ x ∈ keys V 1) : x ≠ h := by
  rw [← Finset.mem_union, fr.used, Finset.mem_compl, Finset.mem_singleton] at hx
  exact hx

theorem Frame.both (fr : Frame U V X t h) (same : Same q V X t h) :
    ∃ a b : F, a ≠ 0 ∧ b ≠ 0 ∧ shade V h a = 1 ∧ shade V h b = -1 := by
  have fits : doubles U + majority V ≤ V.card := fr.fits.2
  rw [fr.real_overlap same, fr.long] at fits
  have sz := key_total V
  rw [fr.long] at sz
  have maj := key_majority V
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < (keys V 0).card by omega)
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (show 0 < (keys V 1).card by omega)
  have nx := sub_ne_zero.mpr (fr.not_hole (Or.inl hx))
  have ny := sub_ne_zero.mpr (fr.not_hole (Or.inr hy))
  refine ⟨x - h, y - h, nx, ny, (positive_iff V h nx).mpr ?_, (fr.negative_iff ny).mpr ?_⟩
  · rwa [sub_add_cancel]
  · rwa [sub_add_cancel]

theorem mark_for {s : F} (e : s = 1 ∨ s = -1) : ∃ ε, s = Plane.mark ε := by
  rcases e with p | n
  · exact ⟨true, p⟩
  · exact ⟨false, n⟩

theorem binary_sign {s u : F} (a : s = 1 ∨ s = -1) (b : u = 1 ∨ u = -1) :
    s = u ∨ s = -u := by
  rcases a with rfl | rfl <;> rcases b with rfl | rfl <;> simp

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve.Eight
