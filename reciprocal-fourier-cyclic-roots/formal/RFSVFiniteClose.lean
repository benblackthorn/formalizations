module

public import RFSVFiniteRatio
public import RFSVSpecialOriginal
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.MetricSpace.Pseudo.Pi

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
omit [Fintype ι] in
theorem one_coordinate (i : ι) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ ε : ℂ in 𝓝 0, ∀ χ : AtLevel ε M.B →ₐ[ℂ] ℂ, Chosen b χ →
      ∀ (q : ι → ℂ) (hq : ∀ j, MvPolynomial.eval q (fixedRows F H ε j) = 0),
        Paired ε M.e (levelEval F H ε q hq) χ → ‖q i - p i‖ < δ := by
  let : Module.Finite ℂ[X] M.B := M.finite
  obtain ⟨m, y, _, hy⟩ := shared_numerator M.e (totalClass F H (MvPolynomial.X i))
  have hv (ε : ℂ) (χ : AtLevel ε M.B →ₐ[ℂ] ℂ) (q : ι → ℂ)
      (hq : ∀ j, MvPolynomial.eval q (fixedRows F H ε j) = 0)
      (h : Paired ε M.e (levelEval F H ε q hq) χ) :
      q i * observe χ M.v ^ m = observe χ y := by
    have he := hy ε _ _ h
    change levelEval F H ε q hq (levelClass F H ε (MvPolynomial.X i)) *
      observe χ M.v ^ m = observe χ y at he
    rwa [levelEval_X] at he
  filter_upwards [hm.ratio M.v h₀.symm.nonzero m y (p i) (hv 0 χ₀ p hz h₀) δ hδ] with ε he
  exact fun χ hc q hq h => he χ hc (q i) (hv ε χ q hq h)

include h₀ hm in
/-- All chosen factors really lie in any prescribed original neighbourhood
once the parameter is small enough. No label is dropped or identified. -/
theorem chosen_near (U : Set (ι → ℂ)) (ho : IsOpen U) (hpu : p ∈ U) :
    ∀ᶠ ε : ℂ in 𝓝 0, ∀ χ : AtLevel ε M.B →ₐ[ℂ] ℂ, Chosen b χ →
      ∃ (q : ι → ℂ) (hq : ∀ i, MvPolynomial.eval q (fixedRows F H ε i) = 0),
        q ∈ U ∧ Paired ε M.e (levelEval F H ε q hq) χ := by
  let : Module.Finite ℂ[X] M.B := M.finite
  obtain ⟨δ, hd, hs⟩ := Metric.isOpen_iff.mp ho _ hpu
  have hall := eventually_all.mpr fun i => one_coordinate F H p hp M hz χ₀ h₀ b hm i δ hd
  filter_upwards [hm.not_pole M.v h₀.symm.nonzero, hall] with ε hv hc
  intro χ hχ
  obtain ⟨q, hq, h⟩ := root_of_character F H ε M.e χ (hv χ hχ)
  refine ⟨q, hq, hs ?_, h⟩
  rw [Metric.mem_ball, dist_pi_lt_iff hd]
  intro i
  rw [dist_eq_norm]
  exact hc i χ hχ q hq h

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.FiniteFibre
