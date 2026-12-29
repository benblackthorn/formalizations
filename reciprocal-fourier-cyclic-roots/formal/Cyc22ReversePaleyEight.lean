module

public import Cyc22ReversePaleyTrines

/-! Return to the exact original two-shift label pair, not an order of that pair. -/

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
  renaming reverse_three → three_points

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Paley

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Mirror

attribute [local instance] primeFact

theorem trine_signed {q : C22ProjectiveRoot} {k : F} {E D : Keys}
    (hk : k ≠ 0) (he : E.card = 3) :
    (∃ w : Signal, SignedWord q k E D w) ↔ Trine E D := by
  constructor
  · rintro ⟨w,h⟩
    exact ⟨he,fun _ hx _ hy => h.three hk he hx hy⟩
  rintro ⟨_,h⟩
  obtain ⟨x,y,z,hxy,hxz,hyz,hr⟩ := three_points he
  have hx : x ∈ E := by simp [hr]
  have hy : y ∈ E := by simp [hr]
  have hz : z ∈ E := by simp [hr]
  exact two_pairs q hk hx hy hy hz hxy hxy hxz hyz (h x hx y hy) (h y hy z hz)

theorem eight_iff {q : C22ProjectiveRoot} {U V : Shore}
    {s t u v : Fin 2} {a b : F} (hr : s ≠ t) (hc : u ≠ v) (hb : b ≠ 0)
    (z : Layout (pulled a b (keys U s)) (pulled a b (keys U t)))
    (hy : pulled a b (keys U t) = short) (he : ((keys V u)ᶜ).card = 3) :
    0 < loss q (sites (U,V)) ↔ Trine (keys V u)ᶜ (keys V v) :=
  (word_test hr hc hb z hy).trans (trine_signed hb he)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Paley
