module

import Cyc22PaleyFiveProbe
public import Cyc22ReverseOverlapOrder

/-! Translate the literal residue labels; take the mean of the four missing majority frequencies. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve

attribute [local instance] primeFact

/-- Restoring y to a moved key gives the original key. -/
@[expose] def moved := @Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.recentre

theorem translated {S : Keys} {x y : F} : x ∈ moved y S ↔ x + y ∈ S := by
  constructor
  · intro h
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h
    rwa [sub_add_cancel]
  · intro h
    exact Finset.mem_image.mpr ⟨x + y, h, add_sub_cancel_right x y⟩

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
  renaming five_shift_cancel → sub_inj

theorem moved_size (y : F) (S : Keys) : (moved y S).card = S.card := by
  rw [moved, recentre, Finset.card_image_of_injOn (sub_inj y).injOn]

theorem moved_compl (y : F) (S : Keys) : (moved y S)ᶜ = moved y Sᶜ := by
  ext x
  rw [Finset.mem_compl, translated, translated, Finset.mem_compl]

/-- The mean is taken on the absent keys, never on the three minority keys. -/
@[expose] def centre (C : Keys) : F := (∑ t ∈ Cᶜ, t) / 4

theorem moved_mean {C : Keys} (n : C.card = 7) :
    ∑ t ∈ (moved (centre C) C)ᶜ, t = 0 := by
  have four : (Cᶜ).card = 4 := by rw [Finset.card_compl, ZMod.card, n]
  rw [moved_compl, moved, recentre, Finset.sum_image (sub_inj (centre C)).injOn,
    Finset.sum_sub_distrib, Finset.sum_const, four, nsmul_eq_mul, centre]
  change (∑ t ∈ Cᶜ, t) - (4 : F) * ((∑ t ∈ Cᶜ, t) / 4) = 0
  rw [mul_comm, div_mul_cancel₀ _ (by decide : (4 : F) ≠ 0), sub_self]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common
