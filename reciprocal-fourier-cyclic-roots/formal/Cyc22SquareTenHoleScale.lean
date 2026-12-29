module

public import Cyc22SquareTenWeightedKeys

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → Z

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Regular

open Cyc22.LengthInterface

namespace Singleton

open Lag.Five

namespace Decade
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Sound
namespace Residue

variable {M N : Finset Z} {d e : Z}

theorem Overlap.units (o : Overlap M N d e) : d ≠ 0 ∧ e ≠ 0 := by
  have h : ¬ (0=d ∨ 0=e) := fun eq => ((o.read 0).mpr eq).1 o.origin.1
  exact ⟨fun a => h (.inl a.symm),fun a => h (.inr a.symm)⟩

theorem scale_inj (d : Z) (hd : d ≠ 0) : Function.Injective (fun x : Z => d⁻¹*x) :=
  fun _ _ h => mul_left_cancel₀ (inv_ne_zero hd) h

/-- Nonzero residues other than one and the specified second position. -/
@[expose] def interior (e : Z) : Finset Z := (units11.erase 1).erase e

/-- Nonzero elements of a set rescaled by the inverse of the chosen key. -/
def scaled (M : Finset Z) (d : Z) := (M.erase 0).image (fun x : Z => d⁻¹*x)

theorem Overlap.inside (o : Overlap M N d e) (size : M.card=5) :
    d⁻¹*e ≠ 0 ∧ d⁻¹*e ≠ 1 ∧ scaled M d ∈ (interior (d⁻¹*e)).powersetCard 4 := by
  have hd := o.units.1
  have inv : d⁻¹*d = 1 := inv_mul_cancel₀ hd
  have inj := scale_inj d hd
  have neq : d⁻¹*e ≠ 1 := fun h => o.apart (inj (inv.trans h.symm))
  refine ⟨mul_ne_zero (inv_ne_zero hd) o.units.2,neq,Finset.mem_powersetCard.mpr ⟨?_,?_⟩⟩
  · intro t ht
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨nz,m⟩ := Finset.mem_erase.mp hx
    have far : ¬(x=d ∨ x=e) := fun h => ((o.read x).mpr h).1 m
    refine Finset.mem_erase.mpr ⟨fun h => far (.inr (inj h)),Finset.mem_erase.mpr
      ⟨fun h => far (.inl (inj (h.trans inv.symm))),Finset.mem_erase.mpr
      ⟨mul_ne_zero (inv_ne_zero hd) nz,Finset.mem_univ _⟩⟩⟩
  · rw [scaled,Finset.card_image_of_injective _ inj,Finset.card_erase_of_mem o.origin.1,size]

theorem Overlap.scale (o : Overlap M N d e) (n : ℕ) (hn : 1 ≤ n) (le : n ≤ 3)
    (h : stop (signs M N) d e n = 0) :
    (∑ t ∈ scaled M d, weightAt 1 (d⁻¹*e) n t) = 0 := by
  let a := d⁻¹
  have inv : a*d=1 := inv_mul_cancel₀ o.units.1
  have term (x : Z) :
      weightAt 1 (d⁻¹*e) n (d⁻¹*x) = a^(n+2) * weightAt d e n x := by
    change (a*x)^n*(a*x-1)*(a*x-a*e) = a^(n+2)*(x^n*(x-d)*(x-e))
    rw [show a*x-1=a*(x-d) by rw [mul_sub,inv],mul_pow,pow_add a n 2]
    ring
  rw [scaled,Finset.sum_image (scale_inj d o.units.1).injOn]
  simp only [term,←Finset.mul_sum,o.zero n hn le h,mul_zero]

end Residue

end Decade

end Singleton

end Regular

end Grading

end Cyc22.Rect
