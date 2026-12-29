module

public import Cyc22ReverseOverlapRemaining

/-! The determinant of the actual border implies the four finite-field comparisons. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve

attribute [local instance] primeFact

open Polynomial

variable {H Y D : Keys} {B : F → F[X]} {p c d : F}

theorem Extracted.forces (a : Extracted H B p c d) (f : Flat Y D B)
    (hd : D.card = 3) : Forcing H Y D p := by
  obtain ⟨m₁, m₂⟩ := a.two_moments f hd
  refine ⟨m₁, m₂, ?_, ⟨layer Y B 1 3 / d, ?_⟩⟩
  · intro t ht v hv
    exact a.cubic_eq f m₁ m₂ ht hv
  · intro t ht v hv
    exact a.quartic_eq f m₂ ht hv

theorem Vanishes.forces {q : C22ProjectiveRoot} {E : Fin 4 → F}
    (h : Order H 3) (z : Vanishes q (key h) E Y D)
    (he : Function.Injective E) (hs : (∑ i, E i) = 0) (hd : D.card = 3) :
    Forcing H Y D (secondE (negative E)) := by
  obtain ⟨B, b, δ, a, f⟩ := all_readbacks h he hs z
  exact a.forces f hd

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common
