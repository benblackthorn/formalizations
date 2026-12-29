module

public import RFT21RecurrenceRingInterface
public import RFT21UniversalMapsInterface

public section

/- The parameter algebra acts by literal polynomial substitution.
   Finite generation is over that base, not over ℂ[S]. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Deletion.Recurrence
open scoped BigOperators Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Koszul Residual
open Readback (slot slot_ext)
namespace Step
variable (D : Step ι)

/-- Map from the parameter algebra to the algebra of the recurrence equations. -/
@[expose] def readBase : D.A →ₐ[ℂ] D.B :=
  Parameter.substitute D.o D.e D.w (s (slot D.J)) (b (slot D.J)) (D.solution D.J le_rfl).door

theorem read_s : D.readBase D.S = s (slot D.J) :=
  Parameter.sub_slot D.o D.e D.w _ _ (D.solution D.J le_rfl).door false

theorem read_b : D.readBase D.inv = b (slot D.J) :=
  Parameter.sub_slot D.o D.e D.w _ _ (D.solution D.J le_rfl).door true

/-- Algebra structure induced by the parameter map. -/
@[expose, instance_reducible] def baseAlgebra : Algebra D.A D.B := D.readBase.toRingHom.toAlgebra
attribute [local instance] baseAlgebra

theorem baseTower : IsScalarTower ℂ D.A D.B :=
  IsScalarTower.of_algebraMap_eq (fun c => (D.readBase.commutes c).symm)

attribute [local instance] baseTower

theorem graph_at : Graph D.V D.o (D.u D.S) (l (slot D.J)) (r (slot D.J)) := by
  have h := D.solution D.J le_rfl
  refine ⟨h.lin,h.anchor,?_⟩
  intro i
  change _ = D.readBase (D.u D.S i)
  rw [u_map,read_s]
  exact h.pairs i

/-- Weighted graph algebra along the universal interpolation. -/
abbrev C := Coords D.V D.o (D.u D.S)

theorem over_base : Module.Finite D.A D.B := by
  let f : D.C →ₐ[D.A] D.B := Universal.lift D.graph_at
  let q := Ideal.Quotient.mkₐ ℂ D.J
  have hit (i : Vars ι) : ∃ a, f a = q (MvPolynomial.X i) := by
    rcases i with k | (j | j)
    · cases k
      · exact ⟨algebraMap D.A D.C D.S,(f.commutes _).trans D.read_s⟩
      · exact ⟨algebraMap D.A D.C D.inv,(f.commutes _).trans D.read_b⟩
    · exact ⟨_,Universal.lift_x D.graph_at j⟩
    · exact ⟨_,Universal.lift_d D.graph_at j⟩
  have onto : Function.Surjective f := by
    intro u
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mkₐ_surjective (R₁:=ℂ) D.J u
    change ∃ a, f a = q p
    induction p using MvPolynomial.induction_on with
    | C z =>
      exact ⟨algebraMap D.A D.C (algebraMap ℂ D.A z),
        (f.commutes _).trans ((D.readBase.commutes z).trans (q.commutes z).symm)⟩
    | add p r hp hr =>
      obtain ⟨a,ha⟩ := hp
      obtain ⟨b,hb⟩ := hr
      exact ⟨a+b,by rw [map_add,map_add,ha,hb]⟩
    | mul_X p i hp =>
      obtain ⟨a,ha⟩ := hp
      obtain ⟨b,hb⟩ := hit i
      exact ⟨a*b,by rw [map_mul,map_mul,ha,hb]⟩
  let : Module.Finite D.A D.C := Parameter.finite D.o D.e D.w D.ne D.col D.live
  exact Module.Finite.of_surjective f.toLinearMap onto

end Step
end Deletion.Recurrence
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
end
