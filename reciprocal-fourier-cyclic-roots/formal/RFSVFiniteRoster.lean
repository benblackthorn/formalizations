module

public import RFSVFiniteMatching
public import RFSVFiniteClose
public import RFSVFiniteNeighbourhood
public import RFSVSpecialModel

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.FiniteFibre

open Polynomial Special Koszul Filter Topology

variable {ι : Type*} [Fintype ι] (F H : ι → MvPolynomial ι ℂ)
  (p : ι → ℂ) (hp : ∀ i, MvPolynomial.eval p (F i) = 0)
  (M : PrincipalChart ℂ[X] (Total F H)
    (specialPoint F H p hp).asIdeal)
  (hz : ∀ i, MvPolynomial.eval p (fixedRows F H 0 i) = 0)
  (χ₀ : AtLevel (0 : ℂ) M.B →ₐ[ℂ] ℂ) (h₀ : Paired 0 M.e (levelEval F H 0 p hz) χ₀)
  (b : M.B) (hm : Marked χ₀ b)

include h₀ hm in
/-- A single ordinary neighbourhood works for every nearby parameter,
including zero. Each member is matched at the exact original root. -/
theorem actual_roster (O : Set (ι → ℂ)) (ho : IsOpen O) (hpo : p ∈ O) :
    ∃ U : Set (ι → ℂ), IsOpen U ∧ p ∈ U ∧ U ⊆ O ∧
      ∀ᶠ ε : ℂ in 𝓝 0, ∃ Z : Finset (ι → ℂ),
        (∀ q, q ∈ Z ↔ q ∈ U ∧ ∀ i, MvPolynomial.eval q (fixedRows F H ε i) = 0) ∧
        ∃ e : Z ≃ {χ : AtLevel ε M.B →ₐ[ℂ] ℂ // Chosen b χ}, ∀ z : Z,
          (∃ hz' : ∀ i, MvPolynomial.eval z.val (fixedRows F H ε i) = 0,
            Paired ε M.e (levelEval F H ε z.val hz') (e z).val) ∧
          Nonempty (PointFactor (fixedRows F H ε) z.val ≃ₐ[ℂ] AtCharacter (e z).val) := by
  obtain ⟨U, hu, hpu, hsub, hf⟩ := near_chosen F H p hp M hz χ₀ h₀ b hm O ho hpo
  have hr := chosen_near F H p hp M hz χ₀ h₀ b hm U hu hpu
  refine ⟨U, hu, hpu, hsub, ?_⟩
  filter_upwards [hf, hr] with ε ha hb
  let : Module.Finite ℂ[X] M.B := M.finite
  let := level_finite M.B ε
  let := characters_finite (A := AtLevel ε M.B)
  let W := {q : ι → ℂ | q ∈ U ∧ ∀ i, MvPolynomial.eval q (fixedRows F H ε i) = 0}
  let J := fun χ : AtLevel ε M.B →ₐ[ℂ] ℂ => Chosen b χ
  let R := fun (q : ι → ℂ) (χ : AtLevel ε M.B →ₐ[ℂ] ℂ) =>
    ∃ hq : ∀ i, MvPolynomial.eval q (fixedRows F H ε i) = 0, Paired ε M.e (levelEval F H ε q hq) χ
  have h₁ (q : ι → ℂ) (hq : q ∈ W) : ∃ χ : Subtype J, R q χ.val := by
    obtain ⟨χ, hc, hχ⟩ := ha q hq.1 hq.2
    exact ⟨⟨χ, hc⟩, hq.2, hχ⟩
  have h₂ (χ : AtLevel ε M.B →ₐ[ℂ] ℂ) (hχ : J χ) : ∃ q ∈ W, R q χ := by
    obtain ⟨q, hq, hqu, hh⟩ := hb χ hχ
    exact ⟨q, ⟨hqu, hq⟩, hq, hh⟩
  have h₃ : ∀ q q' χ, R q χ → R q' χ → q = q' := by
    rintro q q' χ ⟨hq, h⟩ ⟨hq', h'⟩
    exact matching_root_unique F H ε M.e χ q q' hq hq' h h'
  have h₄ : ∀ q χ χ', R q χ → R q χ' → χ = χ' := by
    rintro q χ χ' ⟨_, h⟩ ⟨_, h'⟩
    exact h.unique_right h'
  obtain ⟨Z, hZ, e, he⟩ := matched_finset W J R h₁ h₂ h₃ h₄
  refine ⟨Z, hZ, e, fun z => ⟨he z, ?_⟩⟩
  obtain ⟨hq, h⟩ := he z
  exact matched_factor F H p hp M ε (e z).val z.val hq h

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.FiniteFibre
