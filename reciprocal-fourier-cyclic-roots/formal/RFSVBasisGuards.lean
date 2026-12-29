module

public import RFSVBasisRadius
public import RFSVFiniteSelector

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.FreeBasis

open Polynomial Special FiniteFibre

variable {B : Type*} [CommRing B] [Algebra ℂ B] [Algebra ℂ[X] B]
  [IsScalarTower ℂ ℂ[X] B] {n : ℕ} (β : Module.Basis (Fin n) ℂ[X] B)

open Filter Topology

variable [Module.Finite ℂ[X] B]

theorem centre_drift (b : B) (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ ε : ℂ in 𝓝 0, ∀ χ : AtLevel ε B →ₐ[ℂ] ℂ,
      ‖χ (fibreBasis β ε (fibreCoords β 0 b)) - observe χ b‖ < δ := by
  let a := fibreCoords β 0 b
  have hz : reduceAt (0 : ℂ) B (constantRep β a) = reduceAt (0 : ℂ) B b := by
    rw [← fibreBasis_constant]
    exact fibreBasis_specialize β 0 b
  have hs (χ : AtLevel (0 : ℂ) B →ₐ[ℂ] ℂ) : observe χ (constantRep β a - b) = 0 := by
    change χ (reduceAt (0 : ℂ) B (constantRep β a - b)) = 0
    rw [map_sub, hz, sub_self, map_zero]
  filter_upwards [uniformly_small _ hs δ hd] with ε hε
  intro χ
  have hc := hε χ
  rw [map_sub] at hc
  rw [fibreBasis_constant]
  exact hc

/-- The vector ball, not just its centre, passes both local tests. -/
theorem uniform_guards (b : B) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ ε : ℂ in 𝓝 0, ∀ c : Col n, dist c (fibreCoords β 0 b) < r →
      (∀ χ : AtLevel ε B →ₐ[ℂ] ℂ, Chosen b χ → χ (fibreBasis β ε c) ≠ 0) ∧
      (∀ χ : AtLevel ε B →ₐ[ℂ] ℂ, ¬ Chosen b χ → χ (fibreBasis β ε c) ≠ 1) := by
  have hp : (0 : ℝ) < 1 / 4 := by norm_num
  obtain ⟨r, hr, hh⟩ := nearby_ball β (fibreCoords β 0 b) _ hp
  refine ⟨r, hr, ?_⟩
  filter_upwards [hh, centre_drift β b _ hp] with ε hε hd
  intro c hc
  have close (χ : AtLevel ε B →ₐ[ℂ] ℂ) :
      ‖χ (fibreBasis β ε c) - observe χ b‖ < 1 / 2 := by
    have h := dist_triangle (χ (fibreBasis β ε c))
      (χ (fibreBasis β ε (fibreCoords β 0 b))) (observe χ b)
    simp only [dist_eq_norm] at h
    linarith [hε χ c hc, hd χ]
  constructor
  · intro χ hχ hz
    have h := close χ
    rw [hz, zero_sub, norm_neg] at h
    exact not_lt.mpr hχ h
  · intro χ hχ ho
    have h := close χ
    rw [ho] at h
    apply hχ
    have hl := norm_sub_norm_le (1 : ℂ) (observe χ b)
    rw [norm_one] at hl
    unfold Chosen
    linarith

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.FreeBasis
