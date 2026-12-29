module

public import RFT21ResidualSegmentInterface
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

public section

/- Dimension addition holds for the exact segment, including when
   both factors have points in common or the middle is zero. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Residual
open Koszul
open scoped BigOperators Classical

variable {R : Type} [CommRing R]

variable {U V W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V]
variable [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- Linear equivalence supplied by a bijective complex linear map. -/
@[expose] def invert (f : U →ₗ[ℂ] V) (bij : Function.Bijective f) : U ≃ₗ[ℂ] V where
  toLinearMap := f
  invFun y := Classical.choose (bij.2 y)
  left_inv x := bij.1 (Classical.choose_spec (bij.2 (f x)))
  right_inv y := Classical.choose_spec (bij.2 y)

theorem add_dimensions (fin : Module.Finite ℂ V)
    (f : U →ₗ[ℂ] V) (p : V →ₗ[ℂ] W)
    (inj : Function.Injective f) (sur : Function.Surjective p)
    (ker : ∀ z, p z = 0 ↔ ∃ v, f v = z) :
    Module.Finite ℂ U ∧ Module.Finite ℂ W ∧
    Module.finrank ℂ V = Module.finrank ℂ U + Module.finrank ℂ W := by
  let : Module.Finite ℂ V := fin
  let k : U →ₗ[ℂ] LinearMap.ker p :=
    { toFun := fun u => ⟨f u,(ker _).mpr ⟨u,rfl⟩⟩
      map_add' := fun u v => Subtype.ext (map_add f u v)
      map_smul' := fun c u => Subtype.ext (map_smul f c u) }
  have hk : Function.Bijective k := by
    constructor
    · intro u v h
      exact inj (congrArg Subtype.val h)
    · intro z
      obtain ⟨u,hu⟩ := (ker z.val).mp z.property
      exact ⟨u,Subtype.ext hu⟩
  let r := (LinearMap.range p).subtype
  have hr : Function.Bijective r := by
    constructor
    · exact fun _ _ h => Subtype.ext h
    · intro w
      obtain ⟨v,hv⟩ := sur w
      exact ⟨⟨w,⟨v,hv⟩⟩,rfl⟩
  let ek := invert k hk
  let er := invert r hr
  refine ⟨Module.Finite.of_surjective ek.symm.toLinearMap ek.symm.surjective,
    Module.Finite.of_surjective p sur,?_⟩
  calc
    _ = Module.finrank ℂ (LinearMap.range p) + Module.finrank ℂ (LinearMap.ker p) :=
      (LinearMap.finrank_range_add_finrank_ker p).symm
    _ = _ := by rw [er.finrank_eq,← ek.finrank_eq,add_comm]

theorem product_dimensions [Algebra ℂ R] (I : Ideal R) (x y : R)
    (regular : RegularAt I (x*y)) (fin : Module.Finite ℂ (R ⧸ enlarge I (x*y))) :
    Module.Finite ℂ (R ⧸ enlarge I x) ∧ Module.Finite ℂ (R ⧸ enlarge I y) ∧
    Module.finrank ℂ (R ⧸ enlarge I (x*y)) =
      Module.finrank ℂ (R ⧸ enlarge I x) + Module.finrank ℂ (R ⧸ enlarge I y) := by
  obtain ⟨f,p,_,_,inj,sur,ker⟩ := segment I x y regular
  exact add_dimensions fin f p inj sur ker

end Residual
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
end
