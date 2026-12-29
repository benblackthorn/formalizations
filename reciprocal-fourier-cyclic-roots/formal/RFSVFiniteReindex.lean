module

public import RFSVFiniteSplit

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.FiniteFibre

open Special

variable {A : Type*} [CommRing A] [Algebra ℂ A]

/-- Replace each chosen local factor by the algebra at its own original
label, and keep the remaining product as a separate ring. -/
theorem matched_split [Module.Finite ℂ A] (J : (A →ₐ[ℂ] ℂ) → Prop)
    {X : Type*} (L : X → Type*) [∀ x, CommRing (L x)] [∀ x, Algebra ℂ (L x)]
    (e : X ≃ Subtype J)
    (h : ∀ x : X, Nonempty (L x ≃ₐ[ℂ] AtCharacter (e x).val)) :
    ∃ E : A ≃ₐ[ℂ] ((x : X) → L x) × Piece (fun χ => ¬ J χ),
      ∀ a, (∀ χ : A →ₐ[ℂ] ℂ, J χ → χ a ≠ 0) →
        (∀ χ : A →ₐ[ℂ] ℂ, ¬ J χ → χ a ≠ 1) →
        IsUnit (E a).1 ∧ IsUnit (1 - (E a).2) := by
  classical
  obtain ⟨f, hf⟩ := artin_split J
  let g := (AlgEquiv.piCongrLeft ℂ (fun χ : Subtype J => AtCharacter χ.val) e).symm
  let h' : Piece J ≃ₐ[ℂ] ((x : X) → L x) :=
    g.trans (AlgEquiv.piCongrRight fun x => (Classical.choice (h x)).symm)
  let d := AlgEquiv.prodCongr h' (AlgEquiv.refl : Piece (fun χ => ¬ J χ) ≃ₐ[ℂ] _)
  refine ⟨f.trans d, fun a ha hb => ?_⟩
  obtain ⟨h₁, h₂⟩ := hf a ha hb
  exact ⟨h₁.map h', h₂⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.FiniteFibre
