module

public import Cyc22ElevenResidue
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Group.Int.Units
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorial.Basic

public section

/- The factorial permutation sum is proof-side only.  No verifier
   enumerates it.  Indices may include a final border slot. -/
namespace Cyc22.Eleven

/-- Unit integer sign paired with an exponent modulo eleven. -/
structure Mark where
  /-- Integer unit specifying the sign of a matrix entry. -/
  sign : ℤˣ
  /-- Exponent of the eleventh root in a marked matrix entry. -/
  power : Fin 11

variable {I : Type} {K : Type} [CommRing K]

/-- Matrix evaluating the signed powers of the sample point. -/
@[expose]
def sample (A : Matrix I I Mark) (z : K) : Matrix I I K :=
  Matrix.of fun i j => (((A i j).sign : ℤ) : K) * z ^ (A i j).power.val

theorem period {z : K} (hz : geom z = 0) : z ^ 11 = 1 := by
  have hg : (∑ i ∈ Finset.range (10 + 1), z ^ i) = 0 := by
    rw [Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range]
    exact hz
  have he := geom_sum_mul z 11
  rw [hg, zero_mul] at he
  exact sub_eq_zero.mp he.symm

private def bin (w : ℤ) (e j : ℕ) : ℤ := if e % 11 = j then w else 0

private theorem monomial {z : K} (hz : z ^ 11 = 1) (w : ℤ) (e : ℕ) :
    (w : K) * z ^ e =
      (∑ i : D, z ^ i.val * (bin w e i.val : K)) + z ^ 10 * (bin w e 10 : K) := by
  have hp : z ^ e = z ^ (e % 11) := by
    calc
      _ = z ^ (e % 11 + 11 * (e / 11)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add, pow_mul, hz, one_pow, mul_one]
  rw [hp]
  have lt : e % 11 < 11 := Nat.mod_lt e (by decide)
  by_cases h : e % 11 < 10
  · let j : D := ⟨e % 11, h⟩
    have ne : e % 11 ≠ 10 := by omega
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · rw [bin, ite_eq_left (show e % 11 = j.val from rfl), bin, ite_eq_right ne,
        Int.cast_zero, mul_zero, add_zero]
      exact mul_comm _ _
    · intro i _ hne
      have off : e % 11 ≠ i.val := fun hi => hne (Fin.ext hi.symm)
      rw [bin, ite_eq_right off, Int.cast_zero, mul_zero]
  · have last : e % 11 = 10 := by omega
    rw [last, Finset.sum_eq_zero]
    · rw [zero_add, bin, ite_eq_left last, mul_comm]
    · intro i _
      have hi : i.val < 10 := i.isLt
      have off : e % 11 ≠ i.val := by omega
      rw [bin, ite_eq_right off, Int.cast_zero, mul_zero]

variable [Fintype I] [DecidableEq I]

private def wt (A : Matrix I I Mark) (σ : Equiv.Perm I) : ℤ :=
  (Equiv.Perm.sign σ : ℤ) * ∏ i : I, ((A (σ i) i).sign : ℤ)

private def expn (A : Matrix I I Mark) (σ : Equiv.Perm I) : ℕ :=
  ∑ i : I, (A (σ i) i).power.val

private noncomputable def coeff (A : Matrix I I Mark) (j : ℕ) : ℤ :=
  ∑ σ : Equiv.Perm I, bin (wt A σ) (expn A σ) j

/-- Eleven determinant coefficients split into lower and highest terms. -/
noncomputable def bins (A : Matrix I I Mark) : Bins :=
  ⟨fun i => coeff A i.val, coeff A 10⟩

theorem expansion (A : Matrix I I Mark) {z : K} (hz : geom z = 0) :
    (sample A z).det = (bins A).value z := by
  rw [Matrix.det_apply']
  calc
    _ = ∑ σ : Equiv.Perm I, (wt A σ : K) * z ^ expn A σ := by
      apply Finset.sum_congr rfl
      intro σ _
      simp only [sample, Matrix.of_apply, wt, expn, Int.cast_mul, Int.cast_prod,
        Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      exact (mul_assoc _ _ _).symm
    _ = ∑ σ : Equiv.Perm I,
        ((∑ i : D, z ^ i.val * (bin (wt A σ) (expn A σ) i.val : K)) +
          z ^ 10 * (bin (wt A σ) (expn A σ) 10 : K)) :=
      Finset.sum_congr rfl (fun σ _ => monomial (period hz) (wt A σ) (expn A σ))
    _ = _ := by
      simp only [Bins.value, bins, coeff, Int.cast_sum, Finset.mul_sum,
        Finset.sum_add_distrib]
      rw [Finset.sum_comm]

private theorem unit_wt (A : Matrix I I Mark) (σ : Equiv.Perm I) :
    wt A σ = 1 ∨ wt A σ = -1 := by
  apply Int.isUnit_iff.mp
  unfold wt
  refine (Equiv.Perm.sign σ).isUnit.mul ?_
  refine Finset.prod_induction (s := Finset.univ) _ (fun t : ℤ => IsUnit t)
    (fun _ _ a b => a.mul b) isUnit_one ?_
  exact fun i _ => (A (σ i) i).sign.isUnit

private theorem term_bounds (A : Matrix I I Mark) (i : D) (σ : Equiv.Perm I) :
    -1 ≤ bin (wt A σ) (expn A σ) i.val - bin (wt A σ) (expn A σ) 10 ∧
    bin (wt A σ) (expn A σ) i.val - bin (wt A σ) (expn A σ) 10 ≤ 1 := by
  have hw := unit_wt A σ
  have hi : i.val < 10 := i.isLt
  unfold bin
  split_ifs <;> omega

theorem small_bins (A : Matrix I I Mark) (h : Fintype.card I ≤ 11) :
    (bins A).Small := by
  intro i
  have hcard : Fintype.card (Equiv.Perm I) ≤ 39916800 := by
    rw [Fintype.card_perm]
    exact (Nat.factorial_le h).trans (by decide : Nat.factorial 11 ≤ 39916800)
  let f := fun σ : Equiv.Perm I =>
    bin (wt A σ) (expn A σ) i.val - bin (wt A σ) (expn A σ) 10
  have lo : (∑ _σ : Equiv.Perm I, (-1 : ℤ)) ≤ ∑ σ, f σ :=
    Finset.sum_le_sum fun σ _ => (term_bounds A i σ).1
  have hi : (∑ σ, f σ) ≤ ∑ _σ : Equiv.Perm I, (1 : ℤ) :=
    Finset.sum_le_sum fun σ _ => (term_bounds A i σ).2
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_neg, mul_one] at lo hi
  have hd : (bins A).diff i = ∑ σ, f σ := by
    change coeff A i.val - coeff A 10 = _
    unfold coeff
    rw [← Finset.sum_sub_distrib]
  rw [hd]
  omega

end Cyc22.Eleven
