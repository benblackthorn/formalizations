module

public import RFSVFiniteReindex
public import RFSVFiniteRoster

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.FiniteFibre

open Polynomial Special Koszul Filter Topology

/-- Family of local factors at the original solutions. -/
abbrev OriginalFactors {ι : Type*} (G : ι → MvPolynomial ι ℂ) (Z : Finset (ι → ℂ)) :=
  (z : Z) → PointFactor G z.val

/-- The whole product, in one fixed neighbourhood, with the unchosen factors
still present. The only input beyond the original marked root and open set
is its principal free model. -/
theorem actual_factors {ι : Type*} [Fintype ι] (F H : ι → MvPolynomial ι ℂ)
    (p : ι → ℂ) (hp : ∀ i, MvPolynomial.eval p (F i) = 0)
    (M : PrincipalChart ℂ[X] (Total F H)
    (specialPoint F H p hp).asIdeal)
    (O : Set (ι → ℂ)) (ho : IsOpen O) (hpo : p ∈ O) :
    ∃ (U : Set (ι → ℂ)) (b : M.B), IsOpen U ∧ p ∈ U ∧ U ⊆ O ∧
      reduceAt (0 : ℂ) M.B b * reduceAt (0 : ℂ) M.B b = reduceAt (0 : ℂ) M.B b ∧
      ∀ᶠ ε : ℂ in 𝓝 0, ∃ Z : Finset (ι → ℂ),
        (∀ q, q ∈ Z ↔ q ∈ U ∧ ∀ i, MvPolynomial.eval q (fixedRows F H ε i) = 0) ∧
        ∃ E : AtLevel ε M.B ≃ₐ[ℂ] OriginalFactors (fixedRows F H ε) Z ×
            Piece (fun χ : AtLevel ε M.B →ₐ[ℂ] ℂ => ¬ Chosen b χ),
          ∀ x, (∀ χ : AtLevel ε M.B →ₐ[ℂ] ℂ, Chosen b χ → χ x ≠ 0) →
            (∀ χ : AtLevel ε M.B →ₐ[ℂ] ℂ, ¬ Chosen b χ → χ x ≠ 1) →
            IsUnit (E x).1 ∧ IsUnit (1 - (E x).2) := by
  let : Module.Finite ℂ[X] M.B := M.finite
  obtain ⟨hz, χ₀, h₀⟩ := original_mark F H p hp M
  obtain ⟨b, hm⟩ := mark_exists χ₀
  obtain ⟨U, hu, hpu, hsub, hh⟩ := actual_roster F H p hp M hz χ₀ h₀ b hm O ho hpo
  refine ⟨U, b, hu, hpu, hsub, hm.idem, ?_⟩
  filter_upwards [hh] with ε hε
  let := level_finite M.B ε
  obtain ⟨Z, hZ, e, he⟩ := hε
  exact ⟨Z, hZ, matched_split (fun χ : AtLevel ε M.B →ₐ[ℂ] ℂ => Chosen b χ)
    (fun z : Z => PointFactor (fixedRows F H ε) z.val) e (fun z => (he z).2)⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.FiniteFibre
