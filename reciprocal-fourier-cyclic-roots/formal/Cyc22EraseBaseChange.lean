module

public import Cyc22EraseFibre

public section

/- Specialize the actual moving map on all elements.
   No localization, regularity or reducedness is needed here. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving
open scoped BigOperators Classical
open scoped Classical

variable {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]

/-- Ideal of multiples of the specialization parameter. -/
@[expose] def multiples (s : R) : Ideal R where
  carrier := {x | ∃ y : R, x = s*y}
  zero_mem' := ⟨0,(mul_zero s).symm⟩
  add_mem' := by
    intro x y hx hy
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    exact ⟨a+b,by rw [ha,hb,mul_add]⟩
  smul_mem' := by
    intro c x hx
    obtain ⟨a,ha⟩ := hx
    refine ⟨c*a,?_⟩
    change c*x = s*(c*a)
    rw [ha,mul_left_comm]

theorem multiple_of_zero (s x : R) (h : specialize s x = 0) :
    ∃ y : R, x = s*y := by
  have le : parameterIdeal s ≤ multiples s := by
    apply Ideal.span_le.mpr
    intro a ha
    have e : a = s := ha
    exact ⟨1,by rw [e,mul_one]⟩
  exact le ((special_zero s x).mp h)

/-- Chosen representative of an element of the special fibre quotient. -/
@[expose] def repSpecial (s : R) (z : Fibre s) : R :=
  Classical.choose (Ideal.Quotient.mkₐ_surjective (R₁:=ℂ) (parameterIdeal s) z)

theorem repSpecial_eq (s : R) (z : Fibre s) :
    specialize s (repSpecial s z) = z :=
  Classical.choose_spec (Ideal.Quotient.mkₐ_surjective (R₁:=ℂ) (parameterIdeal s) z)

variable {t : S} {s : R} {φ : S →ₐ[ℂ] R}

/-- Map between special fibres obtained by mapping representatives and specializing. -/
@[expose] def pullSpecial (φ : S →ₐ[ℂ] R) (t : S) (s : R) (z : Fibre t) : Fibre s :=
  specialize s (φ (repSpecial t z))

theorem pullSpecial_eq (e : φ t = s) (x : S) :
    pullSpecial φ t s (specialize t x) = specialize s (φ x) := by
  have hz : specialize t (repSpecial t (specialize t x) - x) = 0 := by
    rw [map_sub,repSpecial_eq,sub_self]
  obtain ⟨u,hu⟩ := multiple_of_zero t _ hz
  have z := congrArg (fun a => specialize s (φ a)) hu
  simp only [map_sub,map_mul,e,parameter_zero,zero_mul] at z
  exact sub_eq_zero.mp z

/-- Algebra map induced on the special fibres by a parameter-preserving map. -/
@[expose] def fibreMap (e : φ t = s) : Fibre t →ₐ[ℂ] Fibre s where
  toFun := pullSpecial φ t s
  map_zero' := by rw [← map_zero (specialize t),pullSpecial_eq e,map_zero,map_zero]
  map_one' := by rw [← map_one (specialize t),pullSpecial_eq e,map_one,map_one]
  map_add' a b := by
    obtain ⟨x,hx⟩ := Ideal.Quotient.mkₐ_surjective (R₁:=ℂ) (parameterIdeal t) a
    obtain ⟨y,hy⟩ := Ideal.Quotient.mkₐ_surjective (R₁:=ℂ) (parameterIdeal t) b
    change specialize t x = a at hx
    change specialize t y = b at hy
    rw [← hx,← hy,← map_add,pullSpecial_eq e,pullSpecial_eq e,pullSpecial_eq e,
      map_add,map_add]
  map_mul' a b := by
    obtain ⟨x,hx⟩ := Ideal.Quotient.mkₐ_surjective (R₁:=ℂ) (parameterIdeal t) a
    obtain ⟨y,hy⟩ := Ideal.Quotient.mkₐ_surjective (R₁:=ℂ) (parameterIdeal t) b
    change specialize t x = a at hx
    change specialize t y = b at hy
    rw [← hx,← hy,← map_mul,pullSpecial_eq e,pullSpecial_eq e,pullSpecial_eq e,
      map_mul,map_mul]
  commutes' c := by
    rw [← (specialize t).commutes,pullSpecial_eq e,φ.commutes,(specialize s).commutes]

theorem fibreMap_on (e : φ t = s) (x : S) :
    fibreMap e (specialize t x) = specialize s (φ x) := pullSpecial_eq e x

end Cyc22.LengthInterface.Erasure.Moving
end
