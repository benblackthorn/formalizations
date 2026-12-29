module

public import Cyc22EraseOpen
public import Cyc22EraseBaseChange

import Mathlib.RingTheory.Localization.Away.Basic

public section

/- A principal restriction on the MOVING algebra passes to the
   special quotient. Regularity is transported before specializing. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
open scoped Classical

variable {R T : Type} [CommRing R] [Algebra ℂ R] [CommRing T] [Algebra ℂ T]

/-- Algebra map realizing restriction to the principal open defined by d. -/
structure Restriction (d : R) where
  /-- Underlying type of the algebra on the principal open. -/
  Target : Type
  /-- Commutative ring structure on the principal restriction target. -/
  [targetRing : CommRing Target]
  /-- Complex algebra structure on the principal restriction target. -/
  [targetAlg : Algebra ℂ Target]
  /-- Restriction homomorphism from the original algebra to the principal open. -/
  arrow : R →ₐ[ℂ] Target
  principal : Principal arrow d

/-- Principal open obtained by localizing at the powers of d. -/
def canonicalOpen (d : R) : Restriction d := by
  let A := Localization (Submonoid.powers d)
  letI : Algebra ℂ A := ((algebraMap R A).comp (algebraMap ℂ R)).toAlgebra
  let ρ : R →ₐ[ℂ] A := { toRingHom := algebraMap R A, commutes' := fun _ => rfl }
  refine ⟨A,ρ,⟨?_,?_,?_⟩⟩
  · refine ⟨IsLocalization.Away.invSelf d,?_⟩
    rw [mul_comm]
    exact IsLocalization.Away.mul_invSelf (S := A) d
  · intro y
    obtain ⟨n,a,ha⟩ := IsLocalization.Away.surj d y
    exact ⟨a,n,by rw [mul_comm]; exact ha.symm⟩
  · intro x hx
    have eqn : algebraMap R A x = algebraMap R A 0 := by rw [map_zero]; exact hx
    obtain ⟨n,h⟩ := IsLocalization.Away.exists_of_eq d eqn
    exact ⟨n,by simpa only [mul_zero] using h⟩

variable {ρ : R →ₐ[ℂ] T} {d : R}

/-- Map induced by restriction on the special fibre. -/
abbrev specialArrow (ρ : R →ₐ[ℂ] T) (s : R) : Fibre s →ₐ[ℂ] Fibre (ρ s) :=
  fibreMap (φ := ρ) (t := s) rfl

theorem restrict_on (ρ : R →ₐ[ℂ] T) (s x : R) :
    specialArrow ρ s (specialize s x) = specialize (ρ s) (ρ x) :=
  fibreMap_on (φ := ρ) (t := s) rfl x

theorem principal_special (loc : Principal ρ d) (s : R) :
    Principal (specialArrow ρ s) (specialize s d) := by
  constructor
  · obtain ⟨v,hv⟩ := loc.unit
    exact ⟨specialize (ρ s) v,by rw [restrict_on,← map_mul,hv,map_one]⟩
  · intro z
    obtain ⟨x,n,hx⟩ := loc.denominator (repSpecial (ρ s) z)
    refine ⟨specialize s x,n,?_⟩
    rw [restrict_on,restrict_on,hx,map_mul,map_pow,repSpecial_eq]
  · intro z hz
    let x := repSpecial s z
    have ex : specialize s x = z := repSpecial_eq s z
    rw [← ex,restrict_on] at hz
    obtain ⟨u,hu⟩ := multiple_of_zero _ _ hz
    obtain ⟨a,n,ha⟩ := loc.denominator u
    have killed : ρ (d^n*x - s*a) = 0 := by
      rw [map_sub,map_mul,map_pow,map_mul,hu,ha,mul_left_comm,sub_self]
    obtain ⟨m,hm⟩ := loc.clear _ killed
    refine ⟨m+n,?_⟩
    have eqn := congrArg (specialize s) hm
    simp only [map_mul,map_sub,map_pow,parameter_zero,zero_mul,sub_zero,map_zero] at eqn
    rw [pow_add,mul_assoc,← ex]
    exact eqn

/-- Injectivity of multiplication by the given element. -/
@[expose] def RegularAt (g : R) : Prop := ∀ x : R, g*x = 0 → x = 0

theorem principal_regular (loc : Principal ρ d) {g : R} (reg : RegularAt g) :
    RegularAt (ρ g) := by
  intro z hz
  obtain ⟨x,n,hx⟩ := loc.denominator z
  have kill : ρ (g*x) = 0 := by rw [map_mul,hx,mul_left_comm,hz,mul_zero]
  obtain ⟨m,hm⟩ := loc.clear _ kill
  have zero : d^m*x = 0 := reg _ (by rw [mul_left_comm]; exact hm)
  apply loc.cancel (m+n)
  rw [pow_add,mul_assoc,← hx,← map_pow,← map_mul,zero,map_zero,mul_zero]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
