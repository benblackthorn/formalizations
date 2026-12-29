module

public import RFT41C14SweepField

public section

/- The field quotient and the two-base-slot presentation at c
   are isomorphic on generators. No support criterion is used. -/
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

variable (c : ℂ)

theorem field_iso (hc : c = 0 ∨ c = 1) :
    ∃ E : D.W c ≃ₐ[ℂ] D.K c,
      (∀ i, E (D.x c i) = l (slot (D.closed c)) i) ∧
      (∀ i, E (D.d c i) = r (slot (D.closed c)) i) := by
  let f : D.W c →ₐ[ℂ] D.K c := Universal.lift (D.field_rows c)
  have fx (i) : f (D.x c i) = l (slot (D.closed c)) i := Universal.lift_x (D.field_rows c) i
  have fd (i) : f (D.d c i) = r (slot (D.closed c)) i := Universal.lift_d (D.field_rows c) i
  have le : D.closed c ≤ RingHom.ker (MvPolynomial.aeval (D.put c)).toRingHom := by
    apply bound_last (D.kill (D.put_rows c hc))
    let j : RawRing ι →ₐ[ℂ] D.W c := MvPolynomial.aeval (D.put c)
    change j (Recurrence.Step.finalRow (ι:=ι) c) = 0
    rw [Recurrence.Step.finalRow,map_sub,j.commutes,sub_eq_zero]
    unfold j
    rw [MvPolynomial.aeval_X]; rfl
  obtain ⟨g,hg⟩ := Recurrence.Step.from_slots (D.closed c) (D.put c) le
  have a : f.comp g = AlgHom.id ℂ (D.K c) := by
    apply slot_ext (D.closed c)
    intro i
    change f (g (slot (D.closed c) i)) = slot (D.closed c) i
    rw [hg]
    rcases i with k | (j | j)
    · cases k
      · exact (f.commutes c).trans (D.closed_s c).symm
      · exact (f.commutes ((D.den c)⁻¹)).trans (D.closed_b c hc).symm
    · exact fx j
    · exact fd j
  have a' : g.comp f = AlgHom.id ℂ (D.W c) := by
    apply Universal.same
    · exact fun z => (g.comp f).commutes z
    · intro i
      change g (f (D.x c i)) = D.x c i
      rw [fx]
      exact hg (.inr (.inl i))
    · intro i
      change g (f (D.d c i)) = D.d c i
      rw [fd]
      exact hg (.inr (.inr i))
  exact ⟨AlgEquiv.ofAlgHom f g a a',fx,fd⟩

theorem finite_closed (hc : c = 0 ∨ c = 1) : Module.Finite ℂ (D.K c) := by
  let : Module.Finite ℂ (D.W c) := D.fixed_finite c hc
  obtain ⟨E,_⟩ := D.field_iso c hc
  exact Module.Finite.of_surjective E.toLinearEquiv.toLinearMap E.surjective

end Plan
end Deletion.Sweep
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
