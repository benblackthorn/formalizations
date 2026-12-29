module

public import RFT21NegativeBox
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

public section

/- Quotient induction, including both original variable copies. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
open BoundaryFibre
open scoped Classical

variable (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] {r : ℝ}

theorem all_in_box
    (h : 0 < r ∧ ((Fintype.card G : ℝ) - 1) * r ≤ Fintype.card G)
    (u : Graph G r) : u ∈ boundedSpace G r := by
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mkₐ_surjective (R₁ := ℂ) (graphIdeal G r) u
  change graphMap G r f ∈ boundedSpace G r
  induction f using MvPolynomial.induction_on with
  | C b =>
    change graphMap G r (algebraMap ℂ (MvPolynomial (G ⊕ G) ℂ) b) ∈ boundedSpace G r
    rw [(graphMap G r).commutes]
    have hmem := (boundedSpace G r).smul_mem b (one_in_box G h)
    rw [Algebra.smul_def b (1 : Graph G r), mul_one] at hmem
    exact hmem
  | add f g hf hg =>
    rw [map_add]
    exact (boundedSpace G r).add_mem hf hg
  | mul_X f i hf =>
    rw [map_mul,mul_comm]
    cases i with
    | inl g => exact source_stable G h g _ hf
    | inr g => exact reciprocal_stable G h g _ hf

theorem graph_finite
    (h : 0 < r ∧ ((Fintype.card G : ℝ) - 1) * r ≤ Fintype.card G) :
    Module.Finite ℂ (Graph G r) := by
  let : Module.Finite ℂ (boundedSpace G r) := box_finite G r
  have onto : Function.Surjective (boundedSpace G r).subtype := by
    intro u
    exact ⟨⟨u,all_in_box G h u⟩,rfl⟩
  exact Module.Finite.of_surjective (boundedSpace G r).subtype onto

theorem ideal_finite : Module.Finite ℂ (idealScheme G) := by
  have same : idealPowers G = negativePowers G 1 := by
    funext χ
    by_cases hz : χ = 0 <;> simp [idealPowers,negativePowers,hz]
  unfold idealScheme
  rw [same]
  exact graph_finite G (r := 1) ⟨by norm_num,by rw [mul_one]; linarith⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
