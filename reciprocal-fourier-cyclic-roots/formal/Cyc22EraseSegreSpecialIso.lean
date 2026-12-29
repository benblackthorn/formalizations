module

public import Cyc22EraseSegreFilterWindow

public section

/- Degree is counted in ordered time products only. The parameter is free. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior.Spread
open scoped BigOperators Classical

variable {R T : Type} [CommRing R] [Algebra ℂ R] [CommRing T] [Algebra ℂ T]
variable {s : R} {P : Param}

theorem unit_at_zero (s : R) (p0 : ev (0:ℂ) P = 1) :
    specialize s (ev s P) = 1 := by
  let e : ℂ →ₐ[ℂ] Fibre s :=
    { toRingHom := algebraMap ℂ (Fibre s), commutes' := fun _ => rfl }
  have he : e (Polynomial.aeval (0:ℂ) P) = e 1 := congrArg e p0
  rw [← Polynomial.aeval_algHom_apply,map_zero,map_one] at he
  change specialize s (Polynomial.aeval s P) = 1
  rw [← Polynomial.aeval_algHom_apply,parameter_zero]
  exact he

/-- The image of the original special quotient covers the whole
    special quotient upstairs. No finiteness hypothesis is used. -/
theorem fibre_onto {ρ : R →ₐ[ℂ] T} (loc : Principal ρ (ev s P))
    (p0 : ev (0:ℂ) P = 1) (u : Fibre s →ₐ[ℂ] Fibre (ρ s))
    (read : ∀ x, u (specialize s x) = specialize (ρ s) (ρ x)) :
    Function.Surjective u := by
  have unit : specialize (ρ s) (ρ (ev s P)) = 1 := by
    rw [← read,unit_at_zero s p0,map_one]
  intro y
  obtain ⟨x,n,hx⟩ := loc.denominator (repSpecial (ρ s) y)
  refine ⟨specialize s x,?_⟩
  rw [read,hx,map_mul,map_pow,unit,one_pow,one_mul,repSpecial_eq]

theorem special_iso {ρ : R →ₐ[ℂ] T} (loc : Principal ρ (ev s P))
    (p0 : ev (0:ℂ) P = 1) :
    ∃ e : Fibre s ≃ₐ[ℂ] Fibre (ρ s), ∀ x, e (specialize s x) = specialize (ρ s) (ρ x) := by
  obtain ⟨u,hu⟩ := evaluate_zero ((specialize (ρ s)).comp ρ) s (parameter_zero (ρ s))
  have read (x : R) : u (specialize s x) = specialize (ρ s) (ρ x) := hu x
  obtain ⟨r,hr⟩ := open_lift loc (specialize s) 1 (by rw [one_mul,unit_at_zero s p0])
  obtain ⟨v,hv⟩ := evaluate_zero r (ρ s) (by rw [hr,parameter_zero])
  have left (x : Fibre s) : v (u x) = x := by
    calc
      _ = v (u (specialize s (repSpecial s x))) := by rw [repSpecial_eq]
      _ = x := by rw [read,hv,hr,repSpecial_eq]
  have inj : Function.Injective u := by
    intro x y h
    exact (left x).symm.trans ((congrArg v h).trans (left y))
  exact ⟨AlgEquiv.ofBijective u ⟨inj,fibre_onto loc p0 u read⟩,read⟩

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior.Spread
end
