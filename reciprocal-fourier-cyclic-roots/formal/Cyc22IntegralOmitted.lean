module

import Cyc22RestNonsquare
public import Cyc22IntegralLengths

/-! Singleton sites on the same two parity fibres and their two omitted residues. -/

public section

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
namespace IntegralJet

variable {Q : Quad} {t : F}

/-- Distinctness is a property of Tracks, not a property of arbitrary Quad data. -/
theorem Tracks.site_injective {C D : Keys} {d : F} (h : Tracks Q C D d) :
    Function.Injective Q.site := by
  rintro (i | i) (j | j) e
  · exact congrArg Sum.inl (Q.pinj e)
  · exact False.elim (h.disjoint i j e)
  · exact False.elim (h.disjoint j i e.symm)
  · exact congrArg Sum.inr (Q.minj e)

theorem site_live (Q : Quad) (s : Side) : Q.site s ≠ 0 := by
  cases s with
  | inl i => exact Q.pnz i
  | inr i => exact Q.mnz i

/-- Image of both four-site groups in the residue field. -/
@[expose] def singletons (Q : Quad) : Keys := Finset.univ.image Q.site

theorem singles (hi : Function.Injective Q.site) : (singletons Q).card = 8 := by
  rw [singletons, Finset.card_image_of_injective _ hi, Finset.card_univ]
  change Fintype.card (Fin 4 ⊕ Fin 4) = 8
  rw [Fintype.card_sum, Fintype.card_fin]

/-- Exclusion of the two unit displacements and coverage of all other nonzero sites. -/
structure Omitted (Q : Quad) (t : F) : Prop where
  excluded : ∀ s, (Q.site s - t) ^ 2 ≠ 1
  covered : ∀ z : F, z ≠ 0 → (z - t) ^ 2 = 1 ∨ ∃ s, Q.site s = z

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble
  renaming tenth_power → tenth

theorem Omitted.even (h : Omitted Q 0) (s : Side) :
    (Q.site s) ^ 8 + (Q.site s) ^ 6 + (Q.site s) ^ 4 + (Q.site s) ^ 2 + 1 = 0 := by
  have he := h.excluded s
  rw [sub_zero] at he
  apply mul_left_cancel₀ (sub_ne_zero.mpr he)
  linear_combination tenth (site_live Q s)

end IntegralJet
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
