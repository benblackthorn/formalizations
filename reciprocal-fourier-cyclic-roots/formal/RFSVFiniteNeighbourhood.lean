module

public import RFSVFiniteRatio
public import RFSVSpecialOriginal
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.MetricSpace.Pseudo.Pi

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.FiniteFibre

open Polynomial Special Koszul Filter Topology

theorem value_continuous {ι : Type*} (r : MvPolynomial ι ℂ[X]) :
    Continuous (fun z : ℂ × (ι → ℂ) => atParameter z.2 z.1 r) := by
  induction r using MvPolynomial.induction_on with
  | C f =>
    simp only [atParameter, MvPolynomial.eval₂Hom_C]
    exact f.continuous.comp continuous_fst
  | add r s hr hs =>
    simp only [_root_.map_add]
    exact hr.add hs
  | mul_X r i hr =>
    simp only [_root_.map_mul]
    have hi : Continuous (fun z : ℂ × (ι → ℂ) => atParameter z.2 z.1 (MvPolynomial.X i)) := by
      simp only [atParameter, MvPolynomial.eval₂Hom_X']
      exact (continuous_apply i).comp continuous_snd
    exact hr.mul hi

variable {ι : Type*} [Fintype ι] (F H : ι → MvPolynomial ι ℂ)
  (p : ι → ℂ) (hp : ∀ i, MvPolynomial.eval p (F i) = 0)
  (M : PrincipalChart ℂ[X] (Total F H)
    (specialPoint F H p hp).asIdeal)
  (hz : ∀ i, MvPolynomial.eval p (fixedRows F H 0 i) = 0)
  (χ₀ : AtLevel (0 : ℂ) M.B →ₐ[ℂ] ℂ) (h₀ : Paired 0 M.e (levelEval F H 0 p hz) χ₀)
  (b : M.B) (hm : Marked χ₀ b)

include h₀ hm in
/-- The reverse implication uses polynomial readings in the source. One
fixed neighbourhood works even when distinct roots collide at zero. -/
theorem near_chosen (O : Set (ι → ℂ)) (ho : IsOpen O) (hpo : p ∈ O) :
    ∃ U : Set (ι → ℂ), IsOpen U ∧ p ∈ U ∧ U ⊆ O ∧
      ∀ᶠ ε : ℂ in 𝓝 0, ∀ (q : ι → ℂ), q ∈ U →
        ∀ hq : ∀ i, MvPolynomial.eval q (fixedRows F H ε i) = 0,
          ∃ χ : AtLevel ε M.B →ₐ[ℂ] ℂ,
            Chosen b χ ∧ Paired ε M.e (levelEval F H ε q hq) χ := by
  obtain ⟨r, _, hr, hr'⟩ := original_open F H p hp M
  obtain ⟨s, _, hs⟩ := original_observable F H p hp M b
  let W := {z : ℂ × (ι → ℂ) |
    atParameter z.2 z.1 r ≠ 0 ∧ (1 : ℝ) / 2 < ‖atParameter z.2 z.1 s‖}
  have hw : IsOpen W :=
    (isOpen_ne_fun (value_continuous r) continuous_const).inter
      (isOpen_lt continuous_const (value_continuous s).norm)
  have hw₀ : ((0, p) : ℂ × (ι → ℂ)) ∈ W := by
    refine ⟨hr, ?_⟩
    have he : atParameter p 0 s = 1 := (hs 0 p hz χ₀ h₀).symm.trans hm.one
    change (1 : ℝ) / 2 < ‖atParameter p 0 s‖
    rw [he, norm_one]
    exact half_lt_self zero_lt_one
  obtain ⟨δ, hd, hsub⟩ := Metric.mem_nhds_iff.mp (hw.mem_nhds hw₀)
  refine ⟨O ∩ Metric.ball p δ, ho.inter Metric.isOpen_ball,
    ⟨hpo, Metric.mem_ball_self hd⟩, Set.inter_subset_left, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hd] with ε hε
  intro q hq h
  have hwq : (ε, q) ∈ W := by
    apply hsub
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt (Metric.mem_ball.mp hε) (Metric.mem_ball.mp hq.2)
  obtain ⟨χ, hχ, _⟩ := hr' ε q h hwq.1
  refine ⟨χ, ?_, hχ⟩
  change (1 : ℝ) / 2 ≤ ‖χ (reduceAt ε M.B b)‖
  rw [hs ε q h χ hχ]
  exact hwq.2.le

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.FiniteFibre
