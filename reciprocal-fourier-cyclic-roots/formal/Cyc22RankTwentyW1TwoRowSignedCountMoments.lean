module

public import Cyc22PrimeInterpolation
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

public section

/-! The two-row class test at the canonical rank-twenty, one-overlap mask. The input is equality
of the literal integer exponent-count vectors. The fifth and sixth moments are derived by
binomial expansion in F11; only closed scalars, literal finite sets and their small sign tests
use decide. This file does not supply the characteristic-zero count equality, choose an affine
chart, or prove any conclusion about the other C22 cases. -/

open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- With the two rows at normalized keys 0 and 1, record the
literal signed multiplicity of the exponent r. -/
@[expose] def c22RankTwentyW1TwoRowExponentCount (T : Finset (ZMod 11)) (j r : ZMod 11) : ℤ :=
  (∑ t ∈ T, if j*t = r then (1 : ℤ) else 0) -
  (∑ t ∈ T, if (j-1)*t+1 = r then (1 : ℤ) else 0)

/-- Power moment of the two-row exponent multiplicities modulo eleven. -/
def c22RankTwentyW1TwoRowCountMoment (T : Finset (ZMod 11)) (j : ZMod 11) (k : ℕ) :
    ZMod 11 :=
  ∑ r : ZMod 11, (c22RankTwentyW1TwoRowExponentCount T j r : ZMod 11)*r^k

private theorem sum_cast_count_mul_pow (T : Finset (ZMod 11))
    (f : ZMod 11 → ZMod 11) (k : ℕ) :
    (∑ r : ZMod 11, (↑(∑ t ∈ T, if f t = r then (1 : ℤ) else 0) : ZMod 11)*r^k) =
      ∑ t ∈ T, (f t)^k := by
  calc
    _ = ∑ r : ZMod 11, ∑ t ∈ T, (↑(if f t = r then (1 : ℤ) else 0) : ZMod 11)*r^k := by
      simp only [Int.cast_sum, Finset.sum_mul]
    _ = ∑ t ∈ T, ∑ r : ZMod 11, (↑(if f t = r then (1 : ℤ) else 0) : ZMod 11)*r^k :=
      Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl (fun t _ => ?_)
      calc
        _ = (↑(if f t = f t then (1 : ℤ) else 0) : ZMod 11)*(f t)^k :=
          Finset.sum_eq_single_of_mem (f t) (Finset.mem_univ _) (by
            intro r _ hr
            simp [Ne.symm hr])
        _ = _ := by simp

/-- Project signed integer multiplicities to exact scalar power sums.
No collisions are discarded in this reindexing. -/
theorem c22RankTwentyW1_twoRowCountMoment_eq (T : Finset (ZMod 11)) (j : ZMod 11) (k : ℕ) :
    c22RankTwentyW1TwoRowCountMoment T j k =
      (∑ t ∈ T, (j*t)^k) - (∑ t ∈ T, ((j-1)*t+1)^k) := by
  unfold c22RankTwentyW1TwoRowCountMoment c22RankTwentyW1TwoRowExponentCount
  simp only [Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
  rw [sum_cast_count_mul_pow T (fun t => j*t) k,
    sum_cast_count_mul_pow T (fun t => j*t-1*t+1) k]

/-- Canonical four-key minority at three, four, five and nine. -/
@[expose] def c22RankTwentyW1CanonicalMinority : Finset (ZMod 11) := {3,4,5,9}

/-- Euler's sign, used here just as the exact fifth power in F11. -/
def c22RankTwentyW1Chi (j : ZMod 11) : ZMod 11 := j^5

private def canonicalPowerSum (k : ℕ) : ZMod 11 :=
  ∑ t ∈ c22RankTwentyW1CanonicalMinority, t^k

private theorem canonical_power_sums :
    canonicalPowerSum 0 = 4 ∧ canonicalPowerSum 1 = -1 ∧ canonicalPowerSum 2 = -1 ∧
    canonicalPowerSum 3 = -1 ∧ canonicalPowerSum 4 = -1 ∧ canonicalPowerSum 5 = 4 ∧
    canonicalPowerSum 6 = -1 := by decide

private theorem canonical_scaled_power_sum (j : ZMod 11) (k : ℕ) :
    (∑ t ∈ c22RankTwentyW1CanonicalMinority, (j*t)^k) = j^k*canonicalPowerSum k := by
  simp only [canonicalPowerSum, mul_pow, Finset.mul_sum]

private theorem canonical_shift_fifth (u : ZMod 11) :
    (∑ t ∈ c22RankTwentyW1CanonicalMinority, (u*t+1)^5) =
      u^5*canonicalPowerSum 5 + 5*u^4*canonicalPowerSum 4 +
      10*u^3*canonicalPowerSum 3 + 10*u^2*canonicalPowerSum 2 +
      5*u*canonicalPowerSum 1 + canonicalPowerSum 0 := by
  calc
    _ = ∑ t ∈ c22RankTwentyW1CanonicalMinority,
        (u^5*t^5 + 5*u^4*t^4 + 10*u^3*t^3 + 10*u^2*t^2 + 5*u*t + t^0) :=
      Finset.sum_congr rfl (fun t _ => by ring)
    _ = _ := by simp only [canonicalPowerSum, Finset.mul_sum, Finset.sum_add_distrib, pow_one]

private theorem canonical_shift_sixth (u : ZMod 11) :
    (∑ t ∈ c22RankTwentyW1CanonicalMinority, (u*t+1)^6) =
      u^6*canonicalPowerSum 6 + 6*u^5*canonicalPowerSum 5 +
      15*u^4*canonicalPowerSum 4 + 20*u^3*canonicalPowerSum 3 +
      15*u^2*canonicalPowerSum 2 + 6*u*canonicalPowerSum 1 + canonicalPowerSum 0 := by
  calc
    _ = ∑ t ∈ c22RankTwentyW1CanonicalMinority,
        (u^6*t^6 + 6*u^5*t^5 + 15*u^4*t^4 + 20*u^3*t^3 + 15*u^2*t^2 + 6*u*t + t^0) :=
      Finset.sum_congr rfl (fun t _ => by ring)
    _ = _ := by simp only [canonicalPowerSum, Finset.mul_sum, Finset.sum_add_distrib, pow_one]

theorem c22RankTwentyW1_canonical_count_moment_five (j : ZMod 11) :
    c22RankTwentyW1TwoRowCountMoment c22RankTwentyW1CanonicalMinority j 5 =
      6 + 5*(c22RankTwentyW1Chi j - c22RankTwentyW1Chi (j-1)) := by
  rcases canonical_power_sums with ⟨h₀,h₁,h₂,h₃,h₄,h₅,_⟩
  rw [c22RankTwentyW1_twoRowCountMoment_eq, canonical_scaled_power_sum, canonical_shift_fifth,
    h₀,h₁,h₂,h₃,h₄,h₅]
  have h (u : ZMod 11) :
      (u+1)^5*4 - (u^5*4 + 5*u^4*(-1) + 10*u^3*(-1) + 10*u^2*(-1) + 5*u*(-1) + 4) =
        -5 + 5*((u+1)^5-u^5) := by ring
  calc
    _ = (-5 : ZMod 11) + 5*(c22RankTwentyW1Chi j - c22RankTwentyW1Chi (j-1)) := by
      simpa only [sub_add_cancel, c22RankTwentyW1Chi] using h (j-1)
    _ = _ := by rw [show (-5 : ZMod 11) = 6 by decide]

theorem c22RankTwentyW1_canonical_count_moment_six (j : ZMod 11) :
    c22RankTwentyW1TwoRowCountMoment c22RankTwentyW1CanonicalMinority j 6 =
      6 - 30*c22RankTwentyW1Chi (j-1) := by
  rcases canonical_power_sums with ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩
  rw [c22RankTwentyW1_twoRowCountMoment_eq, canonical_scaled_power_sum, canonical_shift_sixth,
    h₀,h₁,h₂,h₃,h₄,h₅,h₆]
  have h (u : ZMod 11) :
      (u+1)^6*(-1) -
        (u^6*(-1) + 6*u^5*4 + 15*u^4*(-1) + 20*u^3*(-1) + 15*u^2*(-1) + 6*u*(-1) + 4) =
          -5 - 30*u^5 := by ring
  calc
    _ = (-5 : ZMod 11) - 30*c22RankTwentyW1Chi (j-1) := by
      simpa only [sub_add_cancel, c22RankTwentyW1Chi] using h (j-1)
    _ = _ := by rw [show (-5 : ZMod 11) = 6 by decide]

theorem c22RankTwentyW1_chi_pair_eq_of_canonical_counts (j k : ZMod 11)
    (hCounts : ∀ r : ZMod 11,
      c22RankTwentyW1TwoRowExponentCount c22RankTwentyW1CanonicalMinority j r =
        c22RankTwentyW1TwoRowExponentCount c22RankTwentyW1CanonicalMinority k r) :
    c22RankTwentyW1Chi j = c22RankTwentyW1Chi k ∧
      c22RankTwentyW1Chi (j-1) = c22RankTwentyW1Chi (k-1) := by
  have hMom (d : ℕ) :
      c22RankTwentyW1TwoRowCountMoment c22RankTwentyW1CanonicalMinority j d =
        c22RankTwentyW1TwoRowCountMoment c22RankTwentyW1CanonicalMinority k d := by
    unfold c22RankTwentyW1TwoRowCountMoment
    exact Finset.sum_congr rfl (fun r _ => by rw [hCounts r])
  have hSix := hMom 6
  simp only [c22RankTwentyW1_canonical_count_moment_six] at hSix
  have hShift : c22RankTwentyW1Chi (j-1) = c22RankTwentyW1Chi (k-1) := by
    apply mul_left_cancel₀ (show (30 : ZMod 11) ≠ 0 by decide)
    linear_combination -hSix
  have hFive := hMom 5
  rw [c22RankTwentyW1_canonical_count_moment_five j,
    c22RankTwentyW1_canonical_count_moment_five k, hShift] at hFive
  refine ⟨?_,hShift⟩
  apply mul_left_cancel₀ (show (5 : ZMod 11) ≠ 0 by decide)
  linear_combination hFive

/-- Class of nonendpoint residues with a fixed pair of consecutive character values. -/
def c22RankTwentyW1PairedChiClass (p : ZMod 11 × ZMod 11) : Finset (ZMod 11) :=
  Finset.univ.filter (fun j => j ≠ 0 ∧ j ≠ 1 ∧ (c22RankTwentyW1Chi j,c22RankTwentyW1Chi (j-1)) = p)

private theorem chi_sign_of_ne_zero (r : ZMod 11) :
    r ≠ 0 → c22RankTwentyW1Chi r = 1 ∨ c22RankTwentyW1Chi r = -1 := by
  obtain ⟨i,rfl⟩ := (ZMod.finEquiv 11).surjective r
  fin_cases i <;> decide

theorem c22RankTwentyW1_paired_chi_classes :
    c22RankTwentyW1PairedChiClass (1,1) = {4,5} ∧
    c22RankTwentyW1PairedChiClass (1,-1) = {3,9} ∧
    c22RankTwentyW1PairedChiClass (-1,1) = {2,6,10} ∧
    c22RankTwentyW1PairedChiClass (-1,-1) = {7,8} := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    apply Finset.ext
    intro x
    obtain ⟨i,rfl⟩ := (ZMod.finEquiv 11).surjective x
    simp only [c22RankTwentyW1PairedChiClass,Finset.mem_filter,Finset.mem_univ,true_and]
    fin_cases i <;> decide

/-- For canonical T and the two actual rows normalized to 0 and 1, a
literal three-key minority set disjoint from those rows is forced to be
the unique three-element sign class. The count equality is still explicit. -/
theorem c22RankTwentyW1_minority_eq_of_two_row_canonical_counts (B : Finset (ZMod 11))
    (hCard : B.card = 3) (hB₀ : (0 : ZMod 11) ∉ B) (hB₁ : (1 : ZMod 11) ∉ B)
    (hCounts : ∀ j ∈ B, ∀ k ∈ B, ∀ r : ZMod 11,
      c22RankTwentyW1TwoRowExponentCount c22RankTwentyW1CanonicalMinority j r =
        c22RankTwentyW1TwoRowExponentCount c22RankTwentyW1CanonicalMinority k r) :
    B = {2,6,10} := by
  have hBpos : 0 < B.card := by simpa only [hCard] using (by decide : 0 < (3 : ℕ))
  obtain ⟨j,hj⟩ := Finset.card_pos.mp hBpos
  have noZero (r : ZMod 11) (hr : r ∈ B) : r ≠ 0 :=
    fun h => hB₀ (by simpa only [h] using hr)
  have noOne (r : ZMod 11) (hr : r ∈ B) : r ≠ 1 :=
    fun h => hB₁ (by simpa only [h] using hr)
  have hSub : B ⊆ c22RankTwentyW1PairedChiClass
      (c22RankTwentyW1Chi j,c22RankTwentyW1Chi (j-1)) := by
    intro k hk
    obtain ⟨h,h'⟩ := c22RankTwentyW1_chi_pair_eq_of_canonical_counts k j (hCounts k hk j hj)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, noZero k hk, noOne k hk, by rw [h,h']⟩
  have noTwo (A : Finset (ZMod 11)) (hA : A.card = 2) (hBA : B ⊆ A) : False := by
    have h := Finset.card_le_card hBA
    rw [hCard,hA] at h
    exact (by decide : ¬ (3 : ℕ) ≤ 2) h
  obtain ⟨hPP,hPN,hNP,hNN⟩ := c22RankTwentyW1_paired_chi_classes
  rcases chi_sign_of_ne_zero j (noZero j hj) with hp | hn
  · rcases chi_sign_of_ne_zero (j-1) (sub_ne_zero.mpr (noOne j hj)) with hq | hm
    · exact (noTwo {4,5} (by decide) (by simpa only [hp,hq,hPP] using hSub)).elim
    · exact (noTwo {3,9} (by decide) (by simpa only [hp,hm,hPN] using hSub)).elim
  · rcases chi_sign_of_ne_zero (j-1) (sub_ne_zero.mpr (noOne j hj)) with hq | hm
    · apply Finset.eq_of_subset_of_card_le (by simpa only [hn,hq,hNP] using hSub)
      rw [hCard]; decide
    · exact (noTwo {7,8} (by decide) (by simpa only [hn,hm,hNN] using hSub)).elim

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
