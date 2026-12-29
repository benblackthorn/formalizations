module

public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Algebra.Rat

import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.FieldTheory.Minpoly.Field

public section

/- Rational relations on q-th roots are preserved and reflected by each unit. -/
noncomputable section
namespace BHT1Rational
open Polynomial

variable {q : ℕ} {ζ η : ℂ}

theorem same_zero (hq : 0 < q) (hz : IsPrimitiveRoot ζ q)
    (he : IsPrimitiveRoot η q) (P : Polynomial ℚ) :
    aeval ζ P = 0 ↔ aeval η P = 0 := by
  have eq : minpoly ℚ ζ = minpoly ℚ η :=
    (cyclotomic_eq_minpoly_rat hz hq).symm.trans (cyclotomic_eq_minpoly_rat he hq)
  calc
    _ ↔ minpoly ℚ ζ ∣ P := minpoly.dvd_iff.symm
    _ ↔ minpoly ℚ η ∣ P := by rw [eq]
    _ ↔ _ := minpoly.dvd_iff

theorem coefficients {I : Type} [Fintype I] [NeZero q]
    (hq : 0 < q) (hz : IsPrimitiveRoot ζ q)
    (a : I → ℂ) (c : I → ℚ) (ha : ∀ j, a j ^ q = 1)
    (u : ℕ) (hu : Nat.Coprime u q) :
    (∑ j : I, a j * Rat.castHom ℂ (c j)) = 0 ↔
      (∑ j : I, a j ^ u * Rat.castHom ℂ (c j)) = 0 := by
  let n (j : I) := Classical.choose (hz.eq_pow_of_pow_eq_one (ha j))
  have hn (j : I) : ζ ^ n j = a j :=
    (Classical.choose_spec (hz.eq_pow_of_pow_eq_one (ha j))).2
  let P : Polynomial ℚ := ∑ j : I, X ^ n j * C (c j)
  have cast (r : ℚ) : algebraMap ℚ ℂ r = Rat.castHom ℂ r :=
    (RingHom.map_rat_algebraMap (Rat.castHom ℂ) r).symm
  have ev (x : ℂ) : aeval x P = ∑ j : I, x ^ n j * Rat.castHom ℂ (c j) := by
    simp only [P, map_sum, map_mul, aeval_X_pow, aeval_C, cast]
  have hs (j : I) : (ζ ^ u) ^ n j = a j ^ u := by
    rw [← pow_mul, Nat.mul_comm u (n j), pow_mul, hn]
  have t := same_zero hq hz (hz.pow_of_coprime u hu) P
  simpa only [ev, hs, hn] using t

end BHT1Rational
