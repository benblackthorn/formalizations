module

public import ConductorDescent.Statements.ConjugateMean
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The mean of the squared conjugates

The product of the absolute values is the absolute field norm.
Apply log t ≤ t − 1 to each squared absolute value. Equality in
the sum forces equality term by term, so Kronecker's theorem applies.
-/

public section

namespace ConductorDescent

universe u

open NumberField

private theorem product_bound {K : Type u} [Field K] [NumberField K] {x : K}
    (hi : IsIntegral ℤ x) (hx : x ≠ 0) :
    1 ≤ ∏ φ : K →+* ℂ, ‖φ x‖ := by
  let a : 𝓞 K := ⟨x, hi⟩
  have ha : a ≠ 0 := fun h => hx (congrArg (fun y : 𝓞 K => (y : K)) h)
  rw [Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ) (fun φ => ‖φ x‖)
    (fun φ => ‖φ x‖) (fun _ => rfl), ← norm_prod, ← Algebra.norm_eq_prod_embeddings]
  change 1 ≤ ‖algebraMap ℚ ℂ (Algebra.norm ℚ (a : K))‖
  rw [← Algebra.coe_norm_int, map_intCast, Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr ha)

/-- The sharp mean-square bound for nonzero algebraic integers. -/
theorem mean_square :
    ∀ (K : Type u) [Field K] [NumberField K], ∀ x : K, IsIntegral ℤ x → x ≠ 0 →
      1 ≤ conjugateMean x ∧ (conjugateMean x = 1 ↔ ∃ n : ℕ, 0 < n ∧ x ^ n = 1) := by
  intro K _ _ x hi hx
  let f := fun φ : K →+* ℂ => ‖φ x‖ ^ 2
  have pos (φ : K →+* ℂ) : 0 < f φ :=
    pow_pos (norm_pos_iff.mpr ((map_ne_zero_iff φ φ.injective).mpr hx)) _
  have prod : 1 ≤ ∏ φ, f φ := by
    dsimp [f]
    rw [Finset.prod_pow]
    exact one_le_pow₀ (product_bound hi hx)
  have low : 0 ≤ ∑ φ, Real.log (f φ) := by
    rw [← Real.log_prod (fun i _ => (pos i).ne')]
    exact Real.log_nonneg prod
  have term (φ) (_ : φ ∈ Finset.univ) : Real.log (f φ) ≤ f φ - 1 :=
    Real.log_le_sub_one_of_pos (pos φ)
  have high := Finset.sum_le_sum term
  have total : (∑ φ, (f φ - 1)) = (∑ φ, f φ) - (Fintype.card (K →+* ℂ) : ℝ) := by
    simp [Finset.sum_sub_distrib]
  have hc : 0 < (Fintype.card (K →+* ℂ) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  refine ⟨(le_div_iff₀ hc).mpr ?_, ?_, ?_⟩
  · rw [one_mul]
    exact sub_nonneg.mp (total ▸ low.trans high)
  · intro h
    have he : (∑ φ, f φ) = (Fintype.card (K →+* ℂ) : ℝ) :=
      (div_eq_one_iff_eq hc.ne').mp h
    have eq := (Finset.sum_eq_sum_iff_of_le term).mp
      (le_antisymm high (by rw [total, he, sub_self]; exact low))
    have unit (φ : K →+* ℂ) : ‖φ x‖ = 1 := by
      have hone : f φ = 1 := by
        by_contra ne
        exact (Real.log_lt_sub_one_of_pos (pos φ) ne).ne (eq φ (Finset.mem_univ φ))
      dsimp [f] at hone
      nlinarith [norm_nonneg (φ x)]
    obtain ⟨n, hn, hp⟩ := Embeddings.pow_eq_one_of_norm_eq_one K ℂ hi unit
    exact ⟨n, hn, hp⟩
  · rintro ⟨n, hn, he⟩
    have each (φ : K →+* ℂ) : ‖φ x‖ = 1 :=
      Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, he, map_one]) hn.ne'
    simp [conjugateMean, each, hc.ne']

theorem mean_square_statement : MeanSquare.{u} := mean_square

end ConductorDescent
