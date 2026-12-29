module

public import Cyc22ReverseOverlapReplaced
public import Cyc22ReverseVandermonde

/-! Combine the exact three-hole determinant and two column corrections on each site. -/

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence renaming rootProduct → mass

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve

attribute [local instance] primeFact

open Polynomial

variable {H Y D : Keys} {E : Fin 4 → F} {G : Matrix (Fin 4) (Fin 4) F}

theorem square_at (h : Order H 3) (p x : F) :
    squareTerm (append (key h) x) p =
      slope H p (squareTerm (append (key h) 0) p) x := by
  rw [squareTerm, appended_first, appended_second, split_square, slope, squareTerm,
    appended_first h 0, add_zero]

theorem extracted (h : Order H 3) (a : Aligned E G)
    (B : F → Matrix (Fin 4) (Fin 4) F[X])
    (r : ∀ x, Reduced (append (key h) x) E G (B x)) :
    Extracted H (fun x => (B x).det) (secondE (negative E))
      (squareTerm (append (key h) 0) (secondE (negative E)))
      (Matrix.vandermonde (key h)).det := by
  refine ⟨Matrix.det_vandermonde_ne_zero_iff.mpr (key_injective h), ?_, ?_, ?_⟩
  · intro x
    exact ((r x).read a).1.trans (appended_det h x)
  · intro x
    exact ((r x).read a).2.1
  · intro x
    refine ((r x).read a).2.2.trans ?_
    rw [square_at, appended_det, mass]

theorem all_readbacks {q : C22ProjectiveRoot} (h : Order H 3) (he : Function.Injective E)
    (hs : (∑ i, E i) = 0) (z : Vanishes q (key h) E Y D) :
    ∃ B c d, Extracted H B (secondE (negative E)) c d ∧ Flat Y D B := by
  obtain ⟨G, a⟩ := align he hs
  choose B r using fun x => a.reduces (append (key h) x)
  refine ⟨fun x => (B x).det, _, _, extracted h a B r, ?_⟩
  intro t ht u hu n hn
  exact z.low ht hu B r hn

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common
