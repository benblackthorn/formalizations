module

public import Cyc22PaleyBandSevenSingleBetaFrame
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace Single

open SevenField

namespace Factor

namespace Reciprocal

variable {s : F}

theorem orbit_ne_zero (s : F) : s ≠ 0 → 0 ∉ orbit s := by
  intro hs
  rw [orbit_mem hs,zero_div,← tail_eq,Finset.mem_compl,not_not]
  exact Finset.mem_insert_self _ _

theorem tail_sum {R : Type} [AddCommMonoid R] (f : F → R) :
    ∑ x ∈ tailKeys, f x = f 2 + (f 5 + (f 8 + (f 9 + f 10))) := by
  rw [tailKeys,Finset.sum_insert (by decide : (2:F) ∉ ({5,8,9,10} : Keys)),
    Finset.sum_insert (by decide : (5:F) ∉ ({8,9,10} : Keys)),
    Finset.sum_insert (by decide : (8:F) ∉ ({9,10} : Keys)),
    Finset.sum_insert (by decide : (9:F) ∉ ({10} : Keys)),Finset.sum_singleton]

theorem orbit_size (hs : s ≠ 0) : (orbit s).card = 5 := by
  have hi : Function.Injective (fun t : F => s*t) := fun _ _ => mul_left_cancel₀ hs
  rw [orbit,Finset.card_image_of_injective _ hi]
  simpa using tail_sum (fun _ => (1 : ℕ))

theorem orbit_sum (hs : s ≠ 0) : (∑ x ∈ orbit s, x) = s := by
  have hi : Function.Injective (fun t : F => s*t) := fun _ _ => mul_left_cancel₀ hs
  rw [orbit,Finset.sum_image hi.injOn,tail_sum]
  have char11 : (11 : F) = 0 := by decide
  linear_combination 3*s*char11

theorem center_member {k : F} (hk : k ∈ orbit s) :
    k+2*s = 0 ∨ k+2*s = s ∨ k+2*s = -s ∨ k+2*s = 4*s ∨ k+2*s = -(4*s) := by
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hk
  simp only [tailKeys,Finset.mem_insert,Finset.mem_singleton] at ht
  have he : (11:F) = 0 := by decide
  rcases ht with rfl|rfl|rfl|rfl|rfl
  · exact .inr (.inr (.inr (.inl (by ring))))
  · exact .inr (.inr (.inr (.inr (by linear_combination s*he))))
  · exact .inr (.inr (.inl (by linear_combination s*he)))
  · exact .inl (by linear_combination s*he)
  · exact .inr (.inl (by linear_combination s*he))

end Reciprocal

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
