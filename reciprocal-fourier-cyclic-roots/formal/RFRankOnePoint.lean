module

public import RFAffinePolynomial
public import RFFibrePoints
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.RankOne

open Module Compactness Decone Fibre

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E}
  (P : Patch L) (η : I → ℂ)

omit [Fintype I] [DecidableEq I] in
theorem no_tangent (hn : finrank ℂ E = 1) : IsEmpty P.K := by
  have hr : LinearMap.range (L P.j) = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    exact fun a => ⟨a • P.o, by rw [map_smul, P.unit, smul_eq_mul, mul_one]⟩
  have hdim : finrank ℂ E = finrank ℂ ℂ :=
    hn.trans (CommSemiring.finrank_self ℂ).symm
  have hk : LinearMap.ker (L P.j) = ⊥ :=
    (LinearMap.ker_eq_bot_iff_range_eq_top_of_finrank_eq_finrank hdim).mpr hr
  unfold Patch.K Patch.T
  rw [hk, finrank_bot]
  infer_instance

omit [Fintype I] [DecidableEq I] in
theorem not_incident (hn : finrank ℂ E = 1) (hl : ∀ i, L i ≠ 0)
    (i : I) : L i P.o ≠ 0 := by
  let := no_tangent P hn
  intro h
  apply hl i
  simpa only [h, zero_smul, Fintype.sum_empty, zero_add] using P.coordinates (L i)

omit [Fintype I] [DecidableEq I] in
theorem constant (hn : finrank ℂ E = 1) {A : Type*} [CommRing A] [Algebra ℂ A]
    (v : P.J → A) (i : I) :
    P.atCoords (P.x v) (L i) = algebraMap ℂ A (L i P.o) := by
  let := no_tangent P hn
  rw [P.at_apply, Fintype.sum_empty, add_zero]

omit [DecidableEq I] in
/-- This point exists for every weight vector, not just a good one. -/
theorem point (hn : finrank ℂ E = 1) (hl : ∀ i, L i ≠ 0) :
    Nonempty (Point (P.equations η) ℂ) := by
  let := no_tangent P hn
  let v : P.J → ℂ := Sum.elim (fun _ => 0) fun i => (L i P.o)⁻¹
  refine ⟨⟨v, fun j => ?_⟩⟩
  rw [P.polynomial_eval]
  rcases j with k | i
  · exact isEmptyElim k
  · change P.atCoords (P.x v) (L i) * (L i P.o)⁻¹ - 1 = 0
    rw [constant P hn]
    exact sub_eq_zero.mpr (mul_inv_cancel₀ (not_incident P hn hl i))

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.RankOne
