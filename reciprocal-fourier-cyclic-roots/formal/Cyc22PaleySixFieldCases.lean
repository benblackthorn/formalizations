module

public import Cyc22PaleySixFieldSquares
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SixField

theorem alternatives {q : C22ProjectiveRoot} {U V : Shore}
    (hp : (U,V) ∈ positiveSites q 6 7) :
    U.card = 6 ∧ V.card = 7 ∧ (c22OrderedFourierMinor q U V).rank = 5 ∧
      ((majority U = 5 ∧ majority V = 4 ∧ doubles V = 0) ∨
       (majority U = 3 ∧ majority V = 5 ∧ doubles U = 0)) := by
  obtain ⟨hs,hf,hl⟩ := Finset.mem_filter.mp hp
  obtain ⟨hu,hv⟩ := mem_shape.mp hs
  change U.card = 6 at hu
  change V.card = 7 at hv
  obtain ⟨ha,hb,_⟩ := split_numbers U
  obtain ⟨hc,hd,_⟩ := split_numbers V
  obtain ⟨hr,h₁,h₂⟩ := positive_bounds (q := q) (U := U) (V := V) (by omega) hf hl
  simp only [loss_sites] at hl
  change 0 < (U.card : ℤ) - ((c22OrderedFourierMinor q U V).rank : ℤ) at hl
  omega

theorem forward_face {q : C22ProjectiveRoot} {U V : Shore}
    (hu : U.card = 6) (hv : V.card = 7) (ha : majority U = 5)
    (hd : doubles V = 0) (hm : majority V = 4)
    (hr : (c22OrderedFourierMinor q U V).rank = 5) : Face 5 (keys V 0) (keys V 1) := by
  have hs := key_sizes V
  have ht := key_total V
  have hk := key_majority V
  apply quartic_face (by omega)
  exact actual_fault (q := q) (U := U) (by omega) ha.symm (by decide) (by omega) (by omega)

theorem reverse_face {q : C22ProjectiveRoot} {U V : Shore}
    (hu : U.card = 6) (hv : V.card = 7) (ha : majority U = 3)
    (hd : doubles U = 0) (hm : majority V = 5)
    (hr : (c22OrderedFourierMinor q U V).rank = 5) : Face 4 (keys U 0) (keys U 1) := by
  have hs := key_sizes U
  have ht := key_total U
  have hk := key_majority U
  have he := transpose_fault (q := q) (U := U) (V := V) hv hm (by omega) (by omega)
  exact cubic_face (by omega) (by omega) (he 5 1 rfl (by decide) (by decide))
    (he 4 2 rfl (by decide) (by decide))

end SixField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
