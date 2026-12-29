module

public import RFT21NegativePeak
public import RFT21NegativeEndpoint
public import Mathlib.Order.Setoid.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Set.Finite.Basic

public section

/- Both stated equivalences are kernels of the same normalization,
   on different subtypes. Only an injection into the fibre is needed. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
open BoundaryFibre
open scoped Classical

private theorem finite_kernel {α β : Type} (f : α → β) (S : Set β)
    (hs : S.Finite) (inside : ∀ x, f x ∈ S) : _root_.Finite (Quotient (Setoid.ker f)) := by
  let : Fintype ↥S := hs.fintype
  let readout : Quotient (Setoid.ker f) → ↥S :=
    Quotient.lift (fun x => ⟨f x,inside x⟩) (fun _ _ e => Subtype.ext e)
  apply Finite.of_injective readout
  intro a b
  refine Quotient.inductionOn a ?_
  intro x
  refine Quotient.inductionOn b ?_
  intro y e
  apply Quotient.sound
  change f x = f y
  exact congrArg (fun v : ↥S => v.val) e

variable (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem finite_classes :
    _root_.Finite (Quotient (phaseRelation G)) ∧
    _root_.Finite (Quotient (scalarRelation G)) := by
  let S := fibre (forward G) (backward G) (negativePowers G 1) 0
  have hs : S.Finite := (negative_finite G 1 ⟨by norm_num,by rw [mul_one]; linarith⟩).2
  constructor
  · refine finite_kernel
      (fun x : {v : G → ℂ // (∀ g, ‖v g‖ = 1) ∧ idealOffPeak G v} =>
        fun g => x.val g / x.val 0) S hs ?_
    intro x
    refine normalized G x.val ?_ x.property.2
    intro g hg
    have u := x.property.1 g
    rw [hg,norm_zero] at u
    exact zero_ne_one u
  · refine finite_kernel
      (fun x : {v : G → ℂ // (∀ g, v g ≠ 0) ∧ idealOffPeak G v} =>
        fun g => x.val g / x.val 0) S hs ?_
    intro x
    exact normalized G x.val x.property.1 x.property.2

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
