module

public import RFFibreGaugeNatural

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Fibre

open Module LocalChart Compactness Escape Decone

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E}
  {w : I → ℂ} {R : Finset I} (A : Entry L w R)
  (η : I → ℂ) {S : Type*} [CommRing S] [Algebra ℂ S]

theorem same_reciprocals (z : Ambient E S) (h : I → S) :
    (∀ i, z (A.D.ell i) * h i = 1) ↔ ∀ i, z (L i) * h i = 1 := by
  rw [A.labels]

theorem same_form (h : I → S) : dlog A.D η h = form L η h :=
  congrArg (fun g => form g η h) A.labels

/-- Identification of normalized data for the circuit and the original arrangement. -/
noncomputable abbrev originalData (B : Type*) [CommRing B] [Algebra ℂ B] :
    Normal L A.P.α η B ≃ Original A.P η B where
  toFun p := ⟨p.z, p.h, p.gauge, (same_reciprocals A _ _).mpr p.reciprocal,
    (same_form A η p.h).trans p.critical⟩
  invFun p := ⟨p.z, p.h, p.gauge, (same_reciprocals A _ _).mp p.reciprocal,
    (same_form A η p.h).symm.trans p.critical⟩
  left_inv _p := normal_unique _ _ rfl
  right_inv _p := original_ext _ _ _ rfl rfl

theorem originalData_natural {B : Type*} [CommRing B] [Algebra ℂ B]
    (f : S →ₐ[ℂ] B) (p : Normal L A.P.α η S) :
    changeOriginal A.P f η (originalData A η S p) =
      originalData A η B (changeNormal f p) := by
  exact original_ext _ _ _ rfl rfl

theorem data_z (p : Normal L A.P.α η S) :
    (originalData A η S p).z = p.z := rfl

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Fibre
