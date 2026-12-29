module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Trace
import Mathlib.Algebra.Module.Projective
import Mathlib.Analysis.Complex.Norm

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- The trace sees the whole selected quotient, not just its closed points. -/
theorem trace_of_quotient {A : Type*} [AddCommGroup A] [Module ℂ A] [Module.Finite ℂ A]
    (P : E →L[ℂ] E) (ρ : E →ₗ[ℂ] A) (hs : Function.Surjective ρ)
    (hon : ∀ x, ρ (P x) = ρ x) (hoff : ∀ x, ρ x = 0 → P x = 0) :
    LinearMap.trace ℂ E P.toLinearMap = (Module.finrank ℂ A : ℂ) := by
  obtain ⟨σ, hσ⟩ := ρ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  have hσ' (a : A) : ρ (σ a) = a :=
    congrArg (fun f : A →ₗ[ℂ] A => f a) hσ
  let i := P.toLinearMap.comp σ
  have hleft : i.comp ρ = P.toLinearMap := by
    apply LinearMap.ext
    intro x
    change P (σ (ρ x)) = P x
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply hoff
    rw [map_sub, hσ', sub_self]
  have hright : ρ.comp i = LinearMap.id := by
    apply LinearMap.ext
    intro a
    change ρ (P (σ a)) = a
    rw [hon, hσ']
  rw [← hleft, LinearMap.trace_comp_comm' ρ i, hright, LinearMap.trace_id]

theorem trace_continuousAt_zero (P : ℂ → E →L[ℂ] E) (hc : ContinuousAt P 0) :
    ContinuousAt (fun ε => LinearMap.trace ℂ E (P ε).toLinearMap) 0 := by
  let T : (E →L[ℂ] E) →ₗ[ℂ] ℂ :=
    (LinearMap.trace ℂ E).comp (ContinuousLinearMap.coeLM ℂ)
  exact T.continuous_of_finiteDimensional.continuousAt.comp hc

theorem nat_eq_of_complex_near {a b : ℕ} (h : dist (a : ℂ) (b : ℂ) < 1) : a = b := by
  have sep (m n : ℕ) (hn : n < m) : 1 ≤ dist (m : ℂ) (n : ℂ) := by
    rw [dist_eq_norm, ← Nat.cast_sub hn.le, Complex.norm_natCast]
    have hn' : ((1 : ℕ) : ℝ) ≤ ((m - n : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Nat.succ_le_of_lt (Nat.sub_pos_of_lt hn))
    simpa only [Nat.cast_one] using hn'
  rcases lt_trichotomy a b with hab | hab | hab
  · rw [dist_comm] at h
    exact (not_lt.mpr (sep b a hab) h).elim
  · exact hab
  · exact (not_lt.mpr (sep a b hab) h).elim

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel
