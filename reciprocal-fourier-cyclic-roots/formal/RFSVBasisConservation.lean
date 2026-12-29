module

public import RFSVBasisFamily
import RFSVMarkedTrace
import Mathlib.Topology.MetricSpace.Pseudo.Defs

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.FreeBasis

open Filter Topology Special FiniteFibre

variable {ι : Type*} [Fintype ι]

/-- Local conservation for the actual polynomial point factors. Neither
a finite model nor any generic simplicity or rank hypothesis is supplied. -/
theorem local_conservation (F H : ι → MvPolynomial ι ℂ) (p : ι → ℂ) (O : Set (ι → ℂ))
    (ho : IsOpen O) (hp : p ∈ O) (hz : ∀ i, MvPolynomial.eval p (F i) = 0)
    (hi : ∀ q ∈ O, (∀ i, MvPolynomial.eval q (F i) = 0) → q = p) :
    ∃ U : Set (ι → ℂ), IsOpen U ∧ p ∈ U ∧ U ⊆ O ∧
      ∀ᶠ ε : ℂ in 𝓝 0, ∃ Z : Finset (ι → ℂ),
        (∀ q, q ∈ Z ↔ q ∈ U ∧ ∀ i, MvPolynomial.eval q (fixedRows F H ε i) = 0) ∧
        (∀ q ∈ Z, Module.Finite ℂ (PointFactor (fixedRows F H ε) q)) ∧
        (∑ q ∈ Z, pointLength (fixedRows F H ε) q) = pointLength F p := by
  classical
  obtain ⟨U, hu, hpu, hsub, τ, ht, he⟩ := length_trace F H p O ho hp hz hi
  obtain ⟨Z₀, hz₀, _, ht₀⟩ := he.self_of_nhds
  have hF : fixedRows F H 0 = F := by
    funext i
    simp [fixedRows]
  rw [hF] at hz₀ ht₀
  have hs : Z₀ = {p} := by
    apply Finset.ext
    intro q
    rw [hz₀, Finset.mem_singleton]
    constructor
    · rintro ⟨hq, hqz⟩
      exact hi q (hsub hq) hqz
    · rintro rfl
      exact ⟨hpu, hz⟩
  rw [hs, Finset.sum_singleton] at ht₀
  refine ⟨U, hu, hpu, hsub, ?_⟩
  filter_upwards [he, Metric.continuousAt_iff'.mp ht 1 zero_lt_one] with ε hε hnear
  obtain ⟨Z, hZ, hf, hτε⟩ := hε
  rw [hτε, ht₀] at hnear
  exact ⟨Z, hZ, hf, nat_eq_of_complex_near hnear⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.FreeBasis
