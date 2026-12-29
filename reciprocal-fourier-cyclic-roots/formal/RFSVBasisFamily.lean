module

public import RFSVBasisLengths
import RFSVTubeFibre
import RFSVBasisProjector
import RFSVBasisTrace

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.FreeBasis

open Filter Topology Special FiniteFibre

variable {ι : Type*} [Fintype ι]

/-- Starting only from Euclidean isolation of the original polynomial zero,
construct a continuous function whose values are the actual nearby lengths. -/
theorem length_trace (F H : ι → MvPolynomial ι ℂ) (p : ι → ℂ) (O : Set (ι → ℂ))
    (ho : IsOpen O) (hp : p ∈ O) (hz : ∀ i, MvPolynomial.eval p (F i) = 0)
    (hi : ∀ q ∈ O, (∀ i, MvPolynomial.eval q (F i) = 0) → q = p) :
    ∃ U : Set (ι → ℂ), IsOpen U ∧ p ∈ U ∧ U ⊆ O ∧
      ∃ τ : ℂ → ℂ, ContinuousAt τ 0 ∧
        ∀ᶠ ε : ℂ in 𝓝 0, ∃ Z : Finset (ι → ℂ),
          (∀ q, q ∈ Z ↔ q ∈ U ∧ ∀ i, MvPolynomial.eval q (fixedRows F H ε i) = 0) ∧
          (∀ q ∈ Z, Module.Finite ℂ (PointFactor (fixedRows F H ε) q)) ∧
          τ ε = ((∑ q ∈ Z, pointLength (fixedRows F H ε) q : ℕ) : ℂ) := by
  obtain ⟨M₀⟩ := Tube.perturbation_model_of_unique F H p O ho hp hz hi
  let M := chartOfFree (Polynomial ℂ) (A := Total F H) (Koszul.specialPoint F H p hz).asIdeal M₀
  let : Module.Finite (Polynomial ℂ) M.B := M.finite
  obtain ⟨U, b, hu, hpu, hsub, hb, he⟩ := actual_factors F H p hz M O ho hp
  obtain ⟨c, hτ, hc⟩ := marked_projector M.basis b hb
  refine ⟨U, hu, hpu, hsub, _, hτ, ?_⟩
  filter_upwards [he, hc] with ε hE hC
  obtain ⟨Z, hZ, E, hunit⟩ := hE
  obtain ⟨hid, hone, hzero⟩ := hC
  obtain ⟨hon, hoff⟩ := hunit _ hone hzero
  obtain ⟨hfin, htr⟩ := split_trace M.basis ε E (c ε) hid hon hoff
  obtain ⟨hf, heq⟩ := roster_length _ Z hfin
  exact ⟨Z, hZ, hf, htr.trans (congrArg (fun n : ℕ => (n : ℂ)) heq)⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.FreeBasis
