module

public import PolynomialSums
import PSExtractionSign
import PSFourier
import Mathlib.Basic.Complex.BigOperators
import Mathlib.LinearAlgebra.Pi

/-! Bias one for cubics on a coordinate subspace with a rank correction. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

variable {n k : ℕ}

private theorem law_on_image (T : V k →ₗ[F] V n) (P : V n →ₗ[F] V k)
    (h : Function.LeftInverse P T) :
    ∃ p : Law n, p.MinEntropyAtLeast k ∧ ∀ x, p.mass x ≠ 0 → T (P x) = x := by
  let A := Finset.univ.image T
  have card : A.card = 2 ^ k := by
    rw [Finset.card_image_of_injective _ h.injective]
    simp
  obtain ⟨p, hp, avg⟩ := uniform_law A card.ge
  refine ⟨p, hp, ?_⟩
  intro x hx
  have hxA : x ∈ A := by
    by_contra hout
    exact hx (by simpa [hout] using avg (fun y => if y = x then 1 else 0))
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hxA
  exact congrArg T (h a)

private theorem bias_of_separated_phase (p : Law n) (r s : V n → F)
    (phase : V n → V n → F)
    (h : ∀ x y, p.mass x ≠ 0 → p.mass y ≠ 0 → phase x y = r x + s y) :
    weightedBias p p (fun x => bitSign (r x)) (fun y => bitSign (s y)) phase = 1 := by
  have cancel (a b : F) : bitSign a * (bitSign b * bitSign (a + b)) = 1 := by
    have binary : ∀ t : F, t = 0 ∨ t = 1 := by decide
    rcases binary a with rfl | rfl <;> rcases binary b with rfl | rfl <;>
      simp [bitSign, show (1 : F) + 1 = 0 by decide]
  have term (x y : V n) :
      p.mass x * p.mass y * bitSign (r x) * bitSign (s y) * bitSign (phase x y) =
        p.mass x * p.mass y := by
    by_cases hx : p.mass x = 0
    · simp [hx]
    by_cases hy : p.mass y = 0
    · simp [hy]
    simp only [h x y hx hy, mul_assoc, cancel, mul_one]
  simp only [weightedBias, ← Complex.ofReal_mul, ← Complex.ofReal_sum, term,
    ← Finset.mul_sum, p.total, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_one]

/-- On the first `k` coordinates, the ceiling correction leaves only row and column
terms. Their signs give bias one under the same uniform law on both inputs. -/
theorem cubic_saturation_of_ceiling : CubicCeiling → CubicSaturation := by
  intro ceiling n k hkn f
  let T := Function.ExtendByZero.linearMap F F (Fin.castLE hkn)
  let P := LinearMap.funLeft F F (Fin.castLE hkn)
  have inv : Function.LeftInverse P T := fun a =>
    funext fun i => (Fin.castLE_injective hkn).extend_apply a 0 i
  obtain ⟨p, hp, fix⟩ := law_on_image T P inv
  obtain ⟨H, r, s, ⟨U, W, hH⟩, he⟩ := ceiling n k T.toAffineMap f
  refine ⟨p, fun x => bitSign (r (P x)), fun y => bitSign (s (P y)),
    fun x y => H (P x) (P y), ⟨hp, hp, fun _ => (norm_bitSign _).le,
      fun _ => (norm_bitSign _).le⟩,
    ⟨U ∘ P, W ∘ P, fun x y => hH (P x) (P y)⟩, ?_⟩
  apply bias_of_separated_phase p (r ∘ P) (s ∘ P)
  intro x y hx hy
  have eq := he (P x) (P y)
  rw [LinearMap.coe_toAffineMap, map_add, fix x hx, fix y hy] at eq
  rw [eq, add_comm, ← add_assoc, CharTwo.add_cancel_left]
  rfl

end PolynomialSums
