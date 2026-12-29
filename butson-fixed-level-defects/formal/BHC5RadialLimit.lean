module

public import BHC5RadialCut

public section

/-! Local signed limit for every sufficiently small fixed Euclidean
ball. The density and trace are measurable extensions from a chart;
only the value and continuity of the density at 0 enter the limit.
An application must still identify a normalized Haar change of variables,
its normalization of J, and the contribution from outside the chart. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace Butson.SheetMeasure

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [ProperSpace V] [MeasurableSpace V] [BorelSpace V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem radial_limit (U : V → Matrix ι ι ℂ) (base : U 0 = 1)
    (D : ι → ι → V →L[ℝ] ℂ)
    (diff : ∀ i j, HasFDerivAt (fun x => U x i j) (D i j) 0)
    (ma : Measurable (fun y => meanTrace (U y)))
    (germ : ∀ᶠ y in 𝓝 (0 : V), U y * (U y).conjTranspose = 1 ∧
      (U y).det ∈ ({1, -1} : Set ℂ))
    {b : ℝ} (hb : 0 < b) (iso : ∀ x, curvature (chartLinear D x) = b * ‖x‖ ^ 2)
    (J : V → ℝ) (mj : Measurable J) (cj : ContinuousAt J 0) (hj : 0 < J 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ δ →
      ∀ t : ℕ → ℝ, Tendsto t atTop (𝓝[≠] (0 : ℝ)) →
      (∀ᶠ r : ℕ in atTop, (r : ℝ) * (t r) ^ 2 = 1) →
      Tendsto (fun r => ∫ x : V, chartTerm U t (radialCut J ρ t) r x) atTop
        (𝓝 ((J 0 * (Real.pi / b) ^ ((Module.finrank ℝ V : ℝ) / 2) : ℝ) : ℂ)) ∧
        0 < J 0 * (Real.pi / b) ^ ((Module.finrank ℝ V : ℝ) / 2) := by
  have localdet := chart_det_germ U base D diff (germ.mono (fun _ h => h.2))
  have unitary (x : V) : ∀ᶠ s in 𝓝[≠] (0 : ℝ),
      U (s • x) * (U (s • x)).conjTranspose = 1 :=
    (ray_to_zero x).eventually (germ.mono (fun _ h => h.1))
  have detone (x : V) : ∀ᶠ s in 𝓝[≠] (0 : ℝ), (U (s • x)).det = 1 :=
    (ray_to_zero x).eventually localdet
  obtain ⟨u, op, zero, estimate⟩ := chart_envelope U (chartLinear D) base
    (secant_ray U D diff) unitary detone hb iso (fun w _ => secant_at U D diff w)
  obtain ⟨δ, pos, control⟩ := radialCut_control U cj localdet (b := b / 2) op zero estimate
  refine ⟨δ, pos, ?_⟩
  intro ρ hr small t ht scale
  refine chart_signed_limit U (chartLinear D) base (secant_ray U D diff) unitary detone
    hb iso t ht scale (radialCut J ρ t) hj (half_pos hb)
    (show 0 ≤ ‖J 0‖ + 1 from add_nonneg (norm_nonneg _) zero_le_one) ?_ ?_ ?_
  · exact Eventually.of_forall (radialCut_limit cj hr ht)
  · exact Eventually.of_forall (fun r => (radialCut_measurable U ma mj ρ t r).aestronglyMeasurable)
  · refine ((eventually_ge_atTop (1 : ℕ)).and scale).mono ?_
    rintro r ⟨hp, hs⟩
    exact Eventually.of_forall (control ρ small t r hp hs)

end Butson.SheetMeasure
end
