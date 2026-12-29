module

public import Cyc22PrimeInterpolation
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.FieldTheory.Finite.Basic

public section

/-! C22 r=3,w=1, literal polynomial algebra only. Delete the overlap key c and the two absent
keys mMinus,mPlus from the F11 root product. All three displayed linear factors remain explicit.
A normalized display with one of those three keys at zero permits exact cancellation of X in the
polynomial ring, not division of values at any root. No choice of an affine chart or assignment
of the zero slot to a physical key is made here. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Polynomial

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

theorem c22R3W1_fullLinearRootProduct :
    (∏ x : ZMod 11, ((X : Polynomial (ZMod 11)) - C x)) = X ^ 11 - X := by
  let P : Polynomial (ZMod 11) := X ^ 11 - X
  have hMonic : P.Monic :=
    Polynomial.monic_X_pow_sub (p := (X : Polynomial (ZMod 11)))
      (by norm_num [Polynomial.degree_X])
  have hRoots : P.roots = (Finset.univ : Finset (ZMod 11)).val := by
    simpa only [P, ZMod.card] using (FiniteField.roots_X_pow_card_sub_X (K := ZMod 11))
  have hDegree : P.natDegree = 11 :=
    Polynomial.natDegree_X_pow_sub_X (R := ZMod 11) (by decide : 1 < (11 : ℕ))
  have hCard : P.roots.card = P.natDegree := by
    calc
      _ = (Finset.univ : Finset (ZMod 11)).card := congrArg Multiset.card hRoots
      _ = 11 := by rw [Finset.card_univ, ZMod.card]
      _ = _ := hDegree.symm
  have h := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hMonic hCard
  rw [hRoots] at h
  simpa only [Finset.prod, P] using h

/-- Common site and two absent sites removed in the one-overlap case. -/
@[expose] def c22R3W1HoleSet (c mMinus mPlus : ZMod 11) : Finset (ZMod 11) := {c, mMinus, mPlus}

/-- Monic polynomial on the sites outside the three exceptional keys. -/
@[expose] def c22R3W1NonoverlapRootPolynomial (c mMinus mPlus : ZMod 11) : Polynomial (ZMod 11) :=
  ∏ x ∈ (c22R3W1HoleSet c mMinus mPlus)ᶜ, (X - C x)

private theorem c22R3W1_not_mem_two_holes (c mMinus mPlus : ZMod 11)
    (hcMinus : c ≠ mMinus) (hcPlus : c ≠ mPlus) :
    c ∉ ({mMinus, mPlus} : Finset (ZMod 11)) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨hcMinus, hcPlus⟩

theorem c22R3W1_nonoverlapRootPolynomial_monic_degree (c mMinus mPlus : ZMod 11)
    (hcMinus : c ≠ mMinus) (hcPlus : c ≠ mPlus) (hMinusPlus : mMinus ≠ mPlus) :
    (c22R3W1NonoverlapRootPolynomial c mMinus mPlus).Monic ∧
      (c22R3W1NonoverlapRootPolynomial c mMinus mPlus).natDegree = 8 := by
  have hPair : mMinus ∉ ({mPlus} : Finset (ZMod 11)) := by
    simpa only [Finset.mem_singleton] using hMinusPlus
  have hHoles : (c22R3W1HoleSet c mMinus mPlus).card = 3 := by
    unfold c22R3W1HoleSet
    rw [Finset.card_insert_of_notMem (c22R3W1_not_mem_two_holes c mMinus mPlus hcMinus hcPlus),
      Finset.card_insert_of_notMem hPair, Finset.card_singleton]
  refine ⟨Polynomial.monic_prod_X_sub_C id _, ?_⟩
  unfold c22R3W1NonoverlapRootPolynomial
  rw [Polynomial.natDegree_finsetProd_X_sub_C_eq_card,
      Finset.card_compl, ZMod.card, hHoles]

theorem c22R3W1_nonoverlap_denominator (c mMinus mPlus : ZMod 11)
    (hcMinus : c ≠ mMinus) (hcPlus : c ≠ mPlus) (hMinusPlus : mMinus ≠ mPlus) :
    ((X - C c) * (X - C mMinus) * (X - C mPlus)) *
        c22R3W1NonoverlapRootPolynomial c mMinus mPlus = X ^ 11 - X := by
  have hThree : (∏ x ∈ c22R3W1HoleSet c mMinus mPlus, (X - C x)) =
      (X - C c) * (X - C mMinus) * (X - C mPlus) := by
    unfold c22R3W1HoleSet
    rw [Finset.prod_insert (c22R3W1_not_mem_two_holes c mMinus mPlus hcMinus hcPlus),
      Finset.prod_pair hMinusPlus]
    exact (mul_assoc _ _ _).symm
  rw [← hThree]
  exact (Finset.prod_mul_prod_compl (c22R3W1HoleSet c mMinus mPlus)
    (fun x => X - C x)).trans c22R3W1_fullLinearRootProduct

/-- After one excluded key is displayed as zero, cancel its factor X.
This is a supplied display of the three holes, not a normalization
of the physical overlap key. -/
theorem c22R3W1_nonoverlap_denominator_at_zero (u v : ZMod 11)
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) :
    ((X - C u) * (X - C v)) * c22R3W1NonoverlapRootPolynomial 0 u v = X ^ 10 - 1 := by
  apply mul_left_cancel₀ (show (X : Polynomial (ZMod 11)) ≠ 0 from Polynomial.X_ne_zero)
  calc
    _ = ((X - C (0 : ZMod 11)) * (X - C u) * (X - C v)) *
        c22R3W1NonoverlapRootPolynomial 0 u v := by
      simp only [map_zero, sub_zero]
      ring
    _ = X ^ 11 - X := c22R3W1_nonoverlap_denominator 0 u v hu.symm hv.symm huv
    _ = _ := by ring

theorem c22R3W1_progression_denominator :
    (X ^ 2 - 1) * c22R3W1NonoverlapRootPolynomial 0 (-1) 1 = X ^ 10 - 1 := by
  have hFactors : (X - C (-1 : ZMod 11)) * (X - C (1 : ZMod 11)) = X ^ 2 - 1 := by
    simp only [map_neg, map_one]
    ring
  simpa only [hFactors] using
    c22R3W1_nonoverlap_denominator_at_zero (-1) 1 (by decide) (by decide) (by decide)

theorem c22R3W1_nonprogression_denominator :
    (X ^ 2 - C (4 : ZMod 11) * X + C (3 : ZMod 11)) *
      c22R3W1NonoverlapRootPolynomial 0 1 3 = X ^ 10 - 1 := by
  have hFactors : (X - C (1 : ZMod 11)) * (X - C (3 : ZMod 11)) =
      X ^ 2 - C (4 : ZMod 11) * X + C (3 : ZMod 11) := by
    calc
      _ = X ^ 2 - (C (1 : ZMod 11) + C (3 : ZMod 11)) * X + C (1 : ZMod 11) * C (3 : ZMod 11) :=
        by ring
      _ = _ := by
        rw [← map_add C (1 : ZMod 11) 3, ← map_mul C (1 : ZMod 11) 3,
          show (1 : ZMod 11) + 3 = 4 from by decide, one_mul]
  simpa only [hFactors] using
    c22R3W1_nonoverlap_denominator_at_zero 1 3 (by decide) (by decide) (by decide)

/-- Monic quartic with lower coefficients given in descending degree. -/
@[expose] def c22R3W1MonicQuartic (a b c d : ZMod 11) : Polynomial (ZMod 11) :=
  X ^ 4 + C a * X ^ 3 + C b * X ^ 2 + C c * X + C d

private theorem c22R3W1_quartic_square_expansion (a b c d k : ZMod 11) :
    (c22R3W1MonicQuartic a b c d) ^ 2 - C k =
      X ^ 8 + C (2 * a) * X ^ 7 + C (a ^ 2 + 2 * b) * X ^ 6 +
      C (2 * a * b + 2 * c) * X ^ 5 + C (b ^ 2 + 2 * a * c + 2 * d) * X ^ 4 +
      C (2 * a * d + 2 * b * c) * X ^ 3 + C (c ^ 2 + 2 * b * d) * X ^ 2 +
      C (2 * c * d) * X + C (d ^ 2 - k) := by
  simp only [c22R3W1MonicQuartic, two_mul, map_add, map_mul, map_pow, map_sub]
  ring

/-- The degree-seven through degree-four matching system and the two
lower coefficients in the written tests. The constant subtraction
does not change any of these coefficients. -/
theorem c22R3W1_quartic_square_coefficients (a b c d k : ZMod 11) :
    let P := (c22R3W1MonicQuartic a b c d) ^ 2 - C k
    P.coeff 7 = 2 * a ∧ P.coeff 6 = a ^ 2 + 2 * b ∧
    P.coeff 5 = 2 * a * b + 2 * c ∧ P.coeff 4 = b ^ 2 + 2 * a * c + 2 * d ∧
    P.coeff 3 = 2 * a * d + 2 * b * c ∧ P.coeff 2 = c ^ 2 + 2 * b * d := by
  dsimp only
  rw [c22R3W1_quartic_square_expansion]
  simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
  norm_num

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
