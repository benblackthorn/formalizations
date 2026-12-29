module

public import RFT41C14SweepRows

public section

/- The parameter algebra acts by literal polynomial substitution.
   Finite generation is over that base, not over ℂ[S]. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Deletion.Sweep
open scoped Classical
open Recurrence

variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Koszul Residual
open Readback (slot slot_ext)
namespace Plan
variable (D : Plan ι)

/-- Map of the sweep base to the total quotient. -/
@[expose] def readBase : D.Base →ₐ[ℂ] D.B :=
  D.substitute (s (slot D.J)) (b (slot D.J)) (D.solution D.J le_rfl).door

theorem read_s : D.readBase D.pivot = s (slot D.J) :=
  D.sub_slot _ _ (D.solution D.J le_rfl).door false

theorem read_b : D.readBase D.Bslot = b (slot D.J) :=
  D.sub_slot _ _ (D.solution D.J le_rfl).door true

/-- Algebra structure on the quotient induced by the sweep base map. -/
@[expose, instance_reducible] def baseAlgebra : Algebra D.Base D.B := D.readBase.toRingHom.toAlgebra
attribute [local instance] baseAlgebra
theorem baseTower : IsScalarTower ℂ D.Base D.B :=
  IsScalarTower.of_algebraMap_eq (fun c => (D.readBase.commutes c).symm)
attribute [local instance] baseTower

theorem graph_at : Graph D.V D.o (D.u D.pivot) (l (slot D.J)) (r (slot D.J)) := by
  have h := D.solution D.J le_rfl
  refine ⟨h.lin,h.anchor,?_⟩
  intro i
  change _ = D.readBase (D.u D.pivot i)
  rw [u_map,read_s]
  exact h.pairs i

/-- Graph algebra at the universal sweep parameter. -/
abbrev C := Coords D.V D.o (D.u D.pivot)

theorem over_base : Module.Finite D.Base D.B := by
  let f : D.C →ₐ[D.Base] D.B := Universal.lift D.graph_at
  let q := Ideal.Quotient.mkₐ ℂ D.J
  have hit (i : Vars ι) : ∃ a, f a = q (MvPolynomial.X i) := by
    rcases i with k | (j | j)
    · cases k
      · exact ⟨algebraMap D.Base D.C D.pivot,(f.commutes _).trans D.read_s⟩
      · exact ⟨algebraMap D.Base D.C D.Bslot,(f.commutes _).trans D.read_b⟩
    · exact ⟨_,Universal.lift_x D.graph_at j⟩
    · exact ⟨_,Universal.lift_d D.graph_at j⟩
  have onto : Function.Surjective f := by
    intro u
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mkₐ_surjective (R₁:=ℂ) D.J u
    change ∃ a, f a = q p
    induction p using MvPolynomial.induction_on with
    | C z =>
      exact ⟨algebraMap D.Base D.C (algebraMap ℂ D.Base z),
        (f.commutes _).trans ((D.readBase.commutes z).trans (q.commutes z).symm)⟩
    | add p r hp hr =>
      obtain ⟨a,ha⟩ := hp
      obtain ⟨b,hb⟩ := hr
      exact ⟨a+b,by rw [map_add,map_add,ha,hb]⟩
    | mul_X p i hp =>
      obtain ⟨a,ha⟩ := hp
      obtain ⟨b,hb⟩ := hit i
      exact ⟨a*b,by rw [map_mul,map_mul,ha,hb]⟩
  let : Module.Finite D.Base D.C := D.safe_finite D.pivot ⟨_,D.denominator⟩
  exact Module.Finite.of_surjective f.toLinearMap onto

end Plan
end Deletion.Sweep
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
