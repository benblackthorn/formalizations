module

public import BHMinimalityStatement
public import BHMainTangentCore
import BHMinimalityTransport
import BHMinimalityFamily
import BHMainExceptionalSpaces
import BHT11DirectDot

public section

noncomputable section

namespace BHMinimality

open BHT11Amplify (rational)
open BHMain.Exceptional
open BHT11Prime.MarkCut (Ordered)
open BHT11Direct.Small (compatible over_rat scalar_lower scalar_upper)
open scoped ComplexConjugate

/-- In the real case the unit is a sign. In the nonreal case conjugating
the equation separates its two real unknowns. -/
private theorem separate {c : ℂ} (hc : c * conj c = 1) (x y : ℝ)
    (eq : (x : ℂ) + c * (y : ℂ) = 0) (φ : ℝ →ₗ[ℚ] ℚ) :
    (φ x : ℂ) + c * (φ y : ℂ) = 0 := by
  by_cases fixed : conj c = c
  · rw [fixed, ← pow_two] at hc
    rcases sq_eq_one_iff.mp hc with rfl | rfl
    · have h : x + y = 0 := by
        apply Complex.ofRealHom.injective
        rw [map_add, map_zero]
        simpa using eq
      simpa using congrArg (Rat.castHom ℂ) (congrArg φ h)
    · have h : x + -y = 0 := by
        apply Complex.ofRealHom.injective
        rw [map_add, map_neg, map_zero]
        simpa using eq
      simpa using congrArg (Rat.castHom ℂ) (congrArg φ h)
  · have eq' : (x : ℂ) + conj c * (y : ℂ) = 0 := by
      simpa using congrArg (starRingEnd ℂ) eq
    have d : (conj c - c) * (y : ℂ) = 0 := by
      rw [sub_mul]
      exact sub_eq_zero.mpr (add_left_cancel (eq'.trans eq.symm))
    have hy : y = 0 := by
      exact_mod_cast (mul_eq_zero.mp d).resolve_left (sub_ne_zero.mpr fixed)
    have hx : x = 0 := by simpa [hy] using eq
    simp [hx, hy]

private theorem factor {K : Type} [Field K] (σ : K →+* ℂ) (τ : ℚ →+* K)
    (compatible : ∀ q, σ (τ q) = (q : ℂ)) (u : Fin 4 → ℂ) (a c : ℂ)
    (L M : Fin 4 → ℚ) (h : ∀ j, u j = a * ((L j : ℂ) + c * (M j : ℂ)))
    (x : Fin 4 → K) :
    (∑ j, u j * σ (x j)) =
      a * (σ (∑ j, τ (L j) * x j) + c * σ (∑ j, τ (M j) * x j)) := by
  rw [map_sum, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [h, map_mul, map_mul, compatible, compatible]
  ring

private theorem project {c : ℂ} (hc : c * conj c = 1)
    (X : ↥(space Complex.ofRealHom (family c))) (φ : ℝ →ₗ[ℚ] ℚ) :
    (Matrix.of fun i j => φ (X.val i j)) ∈ space (Rat.castHom ℂ) (family c) := by
  intro i k ne
  obtain ⟨a, L, M, ha, h⟩ := row_form c hc i k ne
  let u (j : Fin 4) := family c i j * conj (family c k j)
  let x (j : Fin 4) := X.val i j - X.val k j
  have hx : (∑ j, u j * Complex.ofRealHom (x j)) = 0 := by
    have mem : Ordered _ _ X.val := X.property
    simpa only [u, x, map_sub] using mem i k ne
  rw [factor _ (Rat.castHom ℝ) compatible u a c L M h] at hx
  have hs := separate hc _ _ ((mul_eq_zero.mp hx).resolve_left ha) φ
  simp only [map_sum, over_rat] at hs
  have work := factor (Rat.castHom ℂ) (RingHom.id ℚ) (fun _ => rfl) u a c L M h
    (fun j => φ (x j))
  rw [show (Rat.castHom ℂ) (∑ j, RingHom.id ℚ (L j) * φ (x j)) +
     c * (Rat.castHom ℂ) (∑ j, RingHom.id ℚ (M j) * φ (x j)) = 0 from hs, mul_zero] at work
  simpa only [u, x, map_sub, Matrix.of_apply] using work

theorem four_equal (c : ℂ) (hc : c * conj c = 1) : EqualRanks (family c) := by
  apply of_full (family_hadamard hc)
  refine le_antisymm ?_ (scalar_lower _)
  rw [rational, full_space, full_space]
  exact scalar_upper _ _ (project hc)

end BHMinimality
end
