module

public import Cyc22JointRamifiedCoefficientNormalization
public import Cyc22ActualMatchedCyclotomic11Residue
public import Mathlib.RingTheory.Norm.Basic

public section

/-! Discharge the abstract fraction and stopping-power hypotheses for the named C22 cyclotomic
integer ring, using its exact positive CRT prime root. The uniformizer here is the literal
ξ_int−1, not the sign-flipped one. A single scalar is returned for all labels. This is not a
local divided-moment or rank argument. -/

noncomputable section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open nonZeroDivisors

attribute [local instance] c22MatchedCyclotomic11Field
attribute [local instance] c22MatchedCyclotomic11CharZero
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

private theorem matchedNumberField (q : C22ProjectiveRoot) :
    NumberField C22MatchedCyclotomic11 := by
  let : IsCyclotomicExtension ({11} : Set ℕ) ℚ C22MatchedCyclotomic11 :=
    c22MatchedCyclotomic11_isCyclotomicExtension q
  exact IsCyclotomicExtension.numberField ({11} : Set ℕ) ℚ C22MatchedCyclotomic11

/-- Integral cyclotomic generator minus one. -/
@[expose] def c22MatchedCyclotomic11RootSubOne (q : C22ProjectiveRoot) :
    C22MatchedCyclotomic11Integers := c22MatchedCyclotomic11IntegralGenerator q - 1

theorem c22MatchedCyclotomic11RootSubOne_norm (q : C22ProjectiveRoot) :
    Algebra.norm ℤ (c22MatchedCyclotomic11RootSubOne q) = (11 : ℤ) := by
  let : IsCyclotomicExtension ({11} : Set ℕ) ℚ C22MatchedCyclotomic11 :=
    c22MatchedCyclotomic11_isCyclotomicExtension q
  let : NumberField C22MatchedCyclotomic11 := matchedNumberField q
  exact (c22MatchedCyclotomic11Generator_isPrimitiveRoot q).norm_toInteger_sub_one_of_prime_ne_two'
    (by decide : (11 : ℕ) ≠ 2)

theorem c22MatchedCyclotomic11RootSubOne_ne_zero (q : C22ProjectiveRoot) :
    c22MatchedCyclotomic11RootSubOne q ≠ 0 := by
  let : NumberField C22MatchedCyclotomic11 := matchedNumberField q
  let : Module.Finite ℤ C22MatchedCyclotomic11Integers := inferInstance
  apply (Algebra.norm_ne_zero_iff (R := ℤ)).mp
  rw [c22MatchedCyclotomic11RootSubOne_norm]; decide

private theorem lt_eleven_pow (n : ℕ) : n < (11 : ℕ)^n := by
  induction n with
  | zero => decide
  | succ n ih =>
      rw [pow_succ]
      omega

/-- A nonzero numerator cannot be divisible by every power of ξ_int−1:
the absolute norm then would be divisible by powers of 11 larger than
itself. No assertion about all elements of a localization is used. -/
theorem c22MatchedCyclotomic11RootSubOne_stoppingPower (q : C22ProjectiveRoot)
    (a : C22MatchedCyclotomic11Integers) (ha : a ≠ 0) :
    ∃ n : ℕ, ¬ (c22MatchedCyclotomic11RootSubOne q)^n ∣ a := by
  let : NumberField C22MatchedCyclotomic11 := matchedNumberField q
  let : Module.Finite ℤ C22MatchedCyclotomic11Integers := inferInstance
  let n := (Algebra.norm ℤ a).natAbs
  have hNorm : Algebra.norm ℤ a ≠ 0 := (Algebra.norm_ne_zero_iff (R := ℤ)).mpr ha
  have hn : 0 < n := by
    change 0 < (Algebra.norm ℤ a).natAbs
    generalize Algebra.norm ℤ a = z at hNorm ⊢
    cases z with
    | ofNat k =>
        cases k with
        | zero => exact (hNorm rfl).elim
        | succ k => exact Nat.succ_pos _
    | negSucc k => exact Nat.succ_pos _
  refine ⟨n,?_⟩
  rintro ⟨b,hb⟩
  have hNormEq : Algebra.norm ℤ a = (11 : ℤ)^n * Algebra.norm ℤ b := by
    calc
      _ = Algebra.norm ℤ ((c22MatchedCyclotomic11RootSubOne q)^n*b) :=
        congrArg (fun z : C22MatchedCyclotomic11Integers => Algebra.norm ℤ z) hb
      _ = _ := by rw [map_mul,map_pow,c22MatchedCyclotomic11RootSubOne_norm]
  have hAbs : n = (11 : ℕ)^n * (Algebra.norm ℤ b).natAbs := by
    simpa only [Int.natAbs_mul,Int.natAbs_pow, show Int.natAbs 11 = 11 by decide] using
      congrArg Int.natAbs hNormEq
  have hDiv : (11 : ℕ)^n ∣ n := ⟨(Algebra.norm ℤ b).natAbs,hAbs⟩
  exact (not_le_of_gt (lt_eleven_pow n)) (Nat.le_of_dvd hn hDiv)

theorem c22MatchedCyclotomic11_exists_integer_fraction (q : C22ProjectiveRoot)
    (x : C22MatchedCyclotomic11) :
    ∃ d a : C22MatchedCyclotomic11Integers, d ≠ 0 ∧
      algebraMap C22MatchedCyclotomic11Integers C22MatchedCyclotomic11 d * x =
        algebraMap C22MatchedCyclotomic11Integers C22MatchedCyclotomic11 a := by
  let : NumberField C22MatchedCyclotomic11 := matchedNumberField q
  obtain ⟨⟨a,d⟩,hx⟩ := IsLocalization.surj (nonZeroDivisors C22MatchedCyclotomic11Integers) x
  exact ⟨d.val,a,mem_nonZeroDivisors_iff_ne_zero.mp d.property,(mul_comm _ _).trans hx⟩

/-- The actual number field now supplies every algebraic normalization
input. To normalize the two channel rows jointly use the disjoint
union of their original labels as I. -/
theorem c22MatchedCyclotomic11_jointIntegralNormalization {I : Type*} [Fintype I]
    (q : C22ProjectiveRoot) (x : I → C22MatchedCyclotomic11) (i₀ : I) (hx : x i₀ ≠ 0) :
    ∃ scale : C22MatchedCyclotomic11, scale ≠ 0 ∧
      ∃ y : I → C22MatchedCyclotomic11Integers,
        (∀ i, algebraMap C22MatchedCyclotomic11Integers C22MatchedCyclotomic11 (y i) = scale*x i) ∧
        ∃ j, c22MatchedCyclotomic11ResidueMap q (y j) ≠ 0 := by
  let : NumberField C22MatchedCyclotomic11 := matchedNumberField q
  exact c22_joint_integral_normalization_of_separation
    (IsFractionRing.injective C22MatchedCyclotomic11Integers C22MatchedCyclotomic11)
    (c22MatchedCyclotomic11RootSubOne q) (c22MatchedCyclotomic11RootSubOne_ne_zero q)
    (c22MatchedCyclotomic11ResidueMap q)
    (c22_residue_zero_iff_pi_dvd_of_kernel _ _
      (c22MatchedCyclotomic11ResidueMap_ker_rootSubOne q))
    (c22MatchedCyclotomic11_exists_integer_fraction q)
    (c22MatchedCyclotomic11RootSubOne_stoppingPower q) x i₀ hx

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
