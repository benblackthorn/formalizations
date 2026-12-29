module

public import Cyc22IntegralMass

/-! Reacquire both signed fibres after normalization, using the original q on the moved masks. -/

public section

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
namespace IntegralJet

open AdjFold.EvenCenter

variable {W : Shore} {z d : F} {Q : Quad}

theorem Tracks.omitted (h : Tracks Q (cuts W 0) (cuts W 1) d) (m : Holes W z) :
    Omitted Q (z - d) := by
  have he (x : F) : x + d ∉ occupied W ↔ (x - (z - d)) ^ 2 = 1 := by
    rw [m.square, show x + d - z = x - (z - d) by ring]
  constructor
  · intro s e
    apply (he _).mpr e
    rw [← cuts_union, Finset.mem_union]
    cases s with
    | inl i => exact Or.inl ((h.left _).mpr (Or.inr ⟨i, rfl⟩))
    | inr i => exact Or.inr ((h.right _).mpr (Or.inr ⟨i, rfl⟩))
  · intro x hx
    by_cases hm : x + d ∈ occupied W
    · have hne : x + d ≠ d := fun e => hx (add_right_cancel (e.trans (zero_add d).symm))
      right
      rw [← cuts_union, Finset.mem_union, h.left, h.right] at hm
      rcases hm with hl | hr
      · obtain ⟨i, hi⟩ := hl.resolve_left hne
        exact ⟨Sum.inl i, add_right_cancel hi⟩
      · obtain ⟨i, hi⟩ := hr.resolve_left hne
        exact ⟨Sum.inr i, add_right_cancel hi⟩
    exact Or.inl ((he _).mp hm)

/-- Alignment of recorded parity slices with the jet parameters. -/
structure Aligned (p : Masks) (Q : Quad) (t d : F) (f g : Digits) : Prop where
  record : Recorded p (cuts p.1 0) (cuts p.1 1) Q d f g
  tracks : Tracks Q (cuts p.2 0) (cuts p.2 1) d
  rowSum : total (cuts p.1 0) + total (cuts p.1 1) = 0
  anchor : (1 : F) ∈ cuts p.1 1 ∨ (-1 : F) ∈ cuts p.1 1
  omitted : Omitted Q t
  centered : d = -2 * t

theorem aligned_record (a : Decoder) (q : C22ProjectiveRoot)
    {p : Masks} (hp : p ∈ centered q) (ha : Anchored p.1) (hm : Holes p.2 z) :
    ∃ Q d f g, Aligned p Q (z - d) d f g := by
  obtain ⟨U, V, R, e, f, g, h⟩ := physical_record q hp
  have hfirst := h.layout.first
  rw [firstKeys, a.even, a.odd] at hfirst
  have hs : (cuts p.1 1).card = 3 := ha.1
  have hl := h.layout.large
  have hor : U = cuts p.1 0 ∧ V = cuts p.1 1 := by
    rcases hfirst with h1 | h1
    · exact h1
    rw [h1.1] at hl
    omega
  rw [hor.1, hor.2] at h
  have r := h.layout.original
  rw [a.even, a.odd] at r
  rw [centered, Finset.mem_filter, centered_coordinates] at hp
  exact ⟨R, e, f, g, h, r, cuts_centered hp.2.1, ha.2, r.omitted hm,
    counted_double hp.2.2 hm r.common⟩

theorem align (a : Decoder) (q : C22ProjectiveRoot) {p : Masks} (hp : p ∈ centered q) :
    ∃ (k : Spins) (Q : Quad) (t d : F) (f g : Digits),
      act k p ∈ centered q ∧ Aligned (act k p) Q t d f g := by
  obtain ⟨k, z, h, ha, hm⟩ := positioned q hp
  obtain ⟨R, e, f, g, r⟩ := aligned_record a q h ha hm
  exact ⟨k, R, z - e, e, f, g, h, r⟩

end IntegralJet
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
