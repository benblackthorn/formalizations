module

public import RFT21RecurrenceIsoInterface
public import RFT21ModuleTraceInterface
public import RFT21KoszulLastInterface

public section

/- The same two scalar cuts as in the original T2.1 graph.
   We now use the packed polynomial ring also as the A-module. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Deletion.Recurrence
open scoped BigOperators Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Koszul Residual
open Readback (slot slot_ext)
namespace Step
variable (D : Step ι)

attribute [local instance] baseAlgebra baseTower
open Comparison

theorem scalar_gap (c : ℂ) : algebraMap D.A D.B (gap D.S c) =
    Ideal.Quotient.mkₐ ℂ D.J (finalRow (ι:=ι) c) := by
  change D.readBase (gap D.S c) = _
  rw [gap,map_sub,D.readBase.commutes,read_s,finalRow,map_sub,
    (Ideal.Quotient.mkₐ ℂ D.J).commutes]
  rfl

theorem compare_iso (c : ℂ) : Nonempty (At D.S c D.B ≃ₐ[ℂ] D.K c) := by
  let f := AlgHom.id ℂ D.B
  have h : f.comp f = f := AlgHom.ext fun _ => rfl
  let E : D.B ≃ₐ[ℂ] D.B := AlgEquiv.ofAlgHom f f h h
  obtain ⟨P,_⟩ := Residual.cut_equiv D.J (finalRow (ι:=ι) c) E
    (algebraMap D.A D.B (gap D.S c)) (D.scalar_gap c)
  exact ⟨P⟩

theorem finite_at (c : ℂ) (hc : c = 0 ∨ c = 1) :
    Module.Finite ℂ (At D.S c D.B) := by
  obtain ⟨E⟩ := D.compare_iso c
  let : Module.Finite ℂ (D.K c) := D.finite_closed c hc
  exact Module.Finite.of_surjective E.symm.toLinearEquiv.toLinearMap E.symm.surjective

theorem regular_at (c : ℂ) (hc : c = 0 ∨ c = 1) :
    Function.Injective (fun z : D.B => algebraMap D.A D.B (gap D.S c) * z) := by
  rw [scalar_gap]
  exact Koszul.last_map D.listed (finalRow (ι:=ι) c) (height ι) (D.finite_closed c hc)

/-- Evaluation of the base at either endpoint. -/
@[expose] def value (c : ℂ) (hc : c = 0 ∨ c = 1) : D.A →ₐ[ℂ] ℂ :=
  Parameter.atValue D.o D.e D.w c (D.allowed c hc)

theorem value_S (c : ℂ) (hc : c = 0 ∨ c = 1) : D.value c hc D.S = c :=
  Parameter.value_s D.o D.e D.w c (D.allowed c hc)

theorem value_den (c : ℂ) (hc : c = 0 ∨ c = 1) : D.value c hc (D.den D.S) ≠ 0 := by
  rw [den,Parameter.natural,value_S]
  exact D.allowed c hc

theorem endpoints_same : Module.finrank ℂ (D.K 0) = Module.finrank ℂ (D.K 1) := by
  have h0 : (0 : ℂ) = 0 ∨ (0 : ℂ) = 1 := Or.inl rfl
  have h1 : (1 : ℂ) = 0 ∨ (1 : ℂ) = 1 := Or.inr rfl
  obtain ⟨u,hu⟩ := frame D.S 0 D.B (D.finite_at 0 h0)
  obtain ⟨v,hv⟩ := frame D.S 1 D.B (D.finite_at 1 h1)
  have lower : Clears D.S (D.den D.S) := clear_base D.o D.e D.w
  have h := equal_card hu hv D.over_base lower
    (D.value 0 h0) (D.value 1 h1) (D.value_S 0 h0) (D.value_S 1 h1)
    (D.value_den 0 h0) (D.value_den 1 h1) (D.regular_at 0 h0) (D.regular_at 1 h1)
  simp only [Fintype.card_fin] at h
  obtain ⟨E⟩ := D.compare_iso 0
  obtain ⟨F⟩ := D.compare_iso 1
  exact E.toLinearEquiv.finrank_eq.symm.trans (h.trans F.toLinearEquiv.finrank_eq)

end Step
end Deletion.Recurrence
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
end
