module

public import PSEval
import PSFourier
import PSSeventhDegree

/-! A nonzero parity of a surjective linear image is a nonzero component. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

/-- A joint bound follows by applying the full rank margin separately to each parity. -/
theorem seventh_output_of_power (hp : SeventhPower) (hs : EvalSumSmul) : SeventhOutput := by
  obtain ⟨C, hC, power⟩ := hp
  refine ⟨C, hC, ?_⟩
  intro n l k b m hnl hlk hkn hb hsize K _ _ e T hT p q hpk hqk H hH L r s out
  choose f hf using fun i => Seventh.degree_three e ((LinearMap.proj i).comp T)
  have repr (i) (x) : eval (f i) x = T ((e x) ^ 7) i := hf i x
  have bias (a : V m) (ha : a ≠ 0) (u v : V n → ℂ) (hu : ∀ x, ‖u x‖ ≤ 1)
      (hv : ∀ y, ‖v y‖ ≤ 1) (B : V n →ₗ[F] V n →ₗ[F] F) :
      weightedBias p q u v (fun x y =>
        eval (∑ i, a i • f i) (x + y) + (∑ i, a i * H x y i) + B x y) ≤
        1 / (2 : ℝ) ^ b := by
    let A := (dotProductBilin F F a).comp T
    have hA : A ≠ 0 := by
      intro hz
      obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
      obtain ⟨x, hx⟩ := hT (Pi.single i 1)
      have step : a ⬝ᵥ T x = 0 := LinearMap.congr_fun hz x
      rw [hx, dotProduct_single, mul_one] at step
      exact hi step
    obtain ⟨g, hg, bound⟩ := power n K e A hA
    have eq (x) : eval (∑ i, a i • f i) x = eval g x := by
      rw [hs Finset.univ a f, hg]
      simp only [repr]
      rfl
    simp_rw [eq]
    exact ((bound l (2 * l - 1) hnl (by omega) (by omega) _ (hH a ha)).2
      k b hlk hkn hb hsize p q hpk hqk u v hu hv B).le
  simpa only [repr, out] using jointTV_of_parity_bias (b := b) hs p q f H L r s bias

end PolynomialSums
