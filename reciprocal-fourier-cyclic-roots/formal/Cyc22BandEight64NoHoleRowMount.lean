module

import Cyc22RestLabels
public import Cyc22BandEight64NoHoleRowCodes
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Seed
  (affine_inj)

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

set_option autoImplicit false

open Polynomial
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64

noncomputable section

open AdjFold.Twelve
open AdjFold.Twelve.DoubleIndex (material slices by_keys fork)
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- Image of a residue set under translation and dilation. -/
@[expose] def mount (z d : K) (S : Finset K) : Finset K :=
  S.image (fun x => z+d*x)

/-- Two residues at opposite offsets from a given center. -/
@[expose] def shortPair (z d : K) : Finset K := {z+d,z-d}

theorem mount_card (z d : K) (hd : d ≠ 0) (S : Finset K) :
    (mount z d S).card = S.card :=
  Finset.card_image_of_injective _ (affine_inj z hd)

theorem mount_mem (z d : K) (hd : d ≠ 0) (S : Finset K) (x : K) :
    x ∈ mount z d S ↔ (x-z)/d ∈ S := by
  rw [mount,Finset.mem_image]
  constructor
  · rintro ⟨y,hy,rfl⟩
    rw [add_sub_cancel_left,mul_comm d, mul_div_cancel_right₀ _ hd]
    exact hy
  · intro h
    refine ⟨(x-z)/d,h,?_⟩
    rw [mul_comm d,div_mul_cancel₀ _ hd,add_comm,sub_add_cancel]

theorem mount_injective (z d : K) (hd : d ≠ 0) : Function.Injective (mount z d) := by
  intro S T same
  ext x
  have mx (A : Finset K) : z+d*x ∈ mount z d A ↔ x ∈ A := by
    rw [mount_mem z d hd,add_sub_cancel_left,mul_comm d,mul_div_cancel_right₀ _ hd]
  rw [← mx S,← mx T,same]

theorem short_ne (z d : K) (hd : d ≠ 0) : z+d ≠ z-d := by
  intro e
  have h : 2*d = 0 := by linear_combination e
  exact hd ((mul_eq_zero.mp h).resolve_left (by decide))

theorem short_card (z d : K) (hd : d ≠ 0) : (shortPair z d).card = 2 :=
  Finset.card_pair (short_ne z d hd)

theorem short_sum (z d : K) (hd : d ≠ 0) :
    (∑ x ∈ shortPair z d,x) = 2*z := by
  rw [shortPair,Finset.sum_pair (short_ne z d hd)]
  ring

/-- The unordered physical pair recovers the midpoint by summing and
the chosen half-step by the fixed sign section. -/
theorem short_unique {z d u v : K} (hd : d ∈ sectionSteps) (hv : v ∈ sectionSteps)
    (eq : shortPair z d = shortPair u v) : z = u ∧ d = v := by
  have h := short_sum z d ((section_steps d).mp hd).1
  rw [eq,short_sum _ _ ((section_steps v).mp hv).1] at h
  have zu : z = u := mul_left_cancel₀ (by decide : (2 : K) ≠ 0) h.symm
  subst u
  have mem : z+d ∈ shortPair z v := by rw [← eq]; exact Finset.mem_insert_self _ _
  rcases Finset.mem_insert.mp mem with e | e
  · exact ⟨rfl,add_left_cancel e⟩
  · have em : z+d = z-v := Finset.mem_singleton.mp e
    rw [sub_eq_add_neg] at em
    exact (section_sign _ hv (add_left_cancel em ▸ hd)).elim

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
