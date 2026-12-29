module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Polynomial

/-- The ten ordered specializations of the positive order-eleven factor. -/
@[expose] def c22OrbitRho (j : Fin 10) : ZMod 39916801 :=
  (27871881 : ZMod 39916801) ^ (j.val + 1)

private theorem c22OrbitRho_base : (27871881 : ZMod 39916801) ^ 11 = 1 := by
  decide

private theorem c22OrbitRho_mod (m : ℕ) :
    (27871881 : ZMod 39916801) ^ m = (27871881 : ZMod 39916801) ^ (m % 11) := by
  calc
    _ = (27871881 : ZMod 39916801) ^ (m % 11 + 11 * (m / 11)) := by
      rw [Nat.mod_add_div]
    _ = _ := by rw [pow_add, pow_mul, c22OrbitRho_base, one_pow, mul_one]

/-- Each nonzero multiplier permutes all eleven exponents. -/
private theorem c22OrbitRho_small :
    ∀ j : Fin 10, c22OrbitRho j ^ 11 = 1 ∧
      (∑ i ∈ Finset.range 11, c22OrbitRho j ^ i) = 0 := by
  intro j
  constructor
  · rw [c22OrbitRho, ← pow_mul, Nat.mul_comm (j.val + 1) 11, pow_mul,
      c22OrbitRho_base, one_pow]
  let step (i : Fin 11) : Fin 11 :=
    ⟨((j.val + 1) * i.val) % 11, Nat.mod_lt _ (by decide)⟩
  have hg : Nat.gcd 11 (j.val + 1) = 1 :=
    (by decide : ∀ t : Fin 10, Nat.gcd 11 (t.val + 1) = 1) j
  have inj : Function.Injective step := by
    intro a b hab
    have hmul : (j.val + 1) * a.val ≡ (j.val + 1) * b.val [MOD 11] :=
      congrArg Fin.val hab
    have h := Nat.ModEq.cancel_left_of_coprime hg hmul
    change a.val % 11 = b.val % 11 at h
    rw [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at h
    exact Fin.ext h
  let e := Equiv.ofBijective step (Finite.injective_iff_bijective.mp inj)
  rw [← Fin.sum_univ_eq_sum_range (fun i => c22OrbitRho j ^ i) 11]
  calc
    _ = ∑ i : Fin 11, (27871881 : ZMod 39916801) ^ (e i).val := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [c22OrbitRho, ← pow_mul]
      exact c22OrbitRho_mod ((j.val + 1) * i.val)
    _ = ∑ i : Fin 11, (27871881 : ZMod 39916801) ^ i.val :=
      Equiv.sum_comp e (fun i : Fin 11 => (27871881 : ZMod 39916801) ^ i.val)
    _ = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun i => (27871881 : ZMod 39916801) ^ i) 11]
      decide

theorem c22OrbitRho_pow_eleven (j : Fin 10) : c22OrbitRho j ^ 11 = 1 :=
  (c22OrbitRho_small j).1

/-- Remove the zeroth term from a full sum; only exponent eleven is exceptional. -/
private theorem c22OrbitRho_moment :
    ∀ k : Fin 21, (∑ j : Fin 10, c22OrbitRho j ^ (k.val + 1)) =
      if k.val = 10 then 10 else -1 := by
  intro k
  let z := (27871881 : ZMod 39916801) ^ (k.val + 1)
  have swap (j : Fin 10) : c22OrbitRho j ^ (k.val + 1) = z ^ (j.val + 1) := by
    unfold z
    rw [c22OrbitRho, ← pow_mul, Nat.mul_comm (j.val + 1) (k.val + 1), pow_mul]
  calc
    _ = ∑ j : Fin 10, z ^ (j.val + 1) := Finset.sum_congr rfl fun j _ => swap j
    _ = ∑ i ∈ Finset.range 10, z ^ (i + 1) :=
      Fin.sum_univ_eq_sum_range (fun i => z ^ (i + 1)) 10
    _ = _ := by
      by_cases h : k.val = 10
      · have hz : z = 1 := by
          unfold z
          rw [h]
          exact c22OrbitRho_base
        simp [hz, h]
      rw [ite_eq_right h]
      have hm : k.val % 11 < 10 := by omega
      let j : Fin 10 := ⟨k.val % 11, hm⟩
      have hz : z = c22OrbitRho j := by
        change (27871881 : ZMod 39916801) ^ (k.val + 1) =
          (27871881 : ZMod 39916801) ^ (k.val % 11 + 1)
        rw [pow_succ, pow_succ, c22OrbitRho_mod k.val]
      have hs : (∑ i ∈ Finset.range (10 + 1), z ^ i) = 0 := by
        rw [hz]
        exact (c22OrbitRho_small j).2
      rw [Finset.sum_range_succ', pow_zero] at hs
      exact eq_neg_of_add_eq_zero_left hs

private theorem c22OrbitRho_index :
    ∀ i t : Fin 11, i.val + (10 - t.val) < 21 ∧
      (i.val + (10 - t.val) = 10 ↔ i = t) := by
  decide

private theorem c22OrbitRho_orthogonal (i t : Fin 11) :
    (∑ j : Fin 10, c22OrbitRho j ^ i.val * c22OrbitRho j ^ (10 - t.val + 1)) =
      if i = t then 10 else -1 := by
  calc
    _ = ∑ j : Fin 10, c22OrbitRho j ^ (i.val + (10 - t.val) + 1) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← pow_add, Nat.add_assoc i.val (10 - t.val) 1]
    _ = if i.val + (10 - t.val) = 10 then 10 else -1 :=
      c22OrbitRho_moment ⟨_, (c22OrbitRho_index i t).1⟩
    _ = _ := by simp only [(c22OrbitRho_index i t).2]

private theorem c22OrbitRho_projection (W : Fin 11 → ZMod 39916801)
    (h : ∀ j : Fin 10, (∑ i : Fin 11, W i * c22OrbitRho j ^ i.val) = 0)
    (t : Fin 11) : W t * 11 = ∑ i : Fin 11, W i := by
  apply sub_eq_zero.mp
  calc
    _ = ∑ i : Fin 11, ((if i = t then W i * 11 else 0) - W i) := by
      rw [Finset.sum_sub_distrib, Fintype.sum_ite_eq']
    _ = ∑ i : Fin 11, W i * (if i = t then 10 else -1) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i = t
      · rw [ite_eq_left hi, ite_eq_left hi]; ring
      · rw [ite_eq_right hi, ite_eq_right hi]; ring
    _ = ∑ i : Fin 11, ∑ j : Fin 10,
          (W i * c22OrbitRho j ^ i.val) * c22OrbitRho j ^ (10 - t.val + 1) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← c22OrbitRho_orthogonal i t, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => (mul_assoc _ _ _).symm)
    _ = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [← Finset.sum_mul, h j, zero_mul]

private theorem c22OrbitRho_flat (W : Fin 11 → ℤ)
    (hbound : ∀ i : Fin 11, |W i - W 0| < 39916801)
    (h : ∀ j : Fin 10,
      (∑ i : Fin 11, (W i : ZMod 39916801) * c22OrbitRho j ^ i.val) = 0)
    (t : Fin 11) : W t = W 0 := by
  have hp := c22OrbitRho_projection (fun i => (W i : ZMod 39916801)) h
  have hi : (11 : ZMod 39916801) * 36288001 = 1 := by decide
  have heq : (W t : ZMod 39916801) = (W 0 : ZMod 39916801) := by
    have hmul := congrArg (fun z : ZMod 39916801 => z * 36288001)
      ((hp t).trans (hp 0).symm)
    simpa only [mul_assoc, hi, mul_one] using hmul
  have hd : (39916801 : ℤ) ∣ W t - W 0 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (W t - W 0) 39916801).mp
    rw [Int.cast_sub, heq, sub_self]
  apply sub_eq_zero.mp
  rcases le_total 0 (W t - W 0) with hs | hs
  · exact Int.eq_zero_of_dvd_of_nonneg_of_lt hs
      (lt_of_le_of_lt (le_abs_self _) (hbound t)) hd
  · apply neg_eq_zero.mp
    exact Int.eq_zero_of_dvd_of_nonneg_of_lt (neg_nonneg.mpr hs)
      (lt_of_le_of_lt (neg_le_abs _) (hbound t)) (dvd_neg.mpr hd)

private def c22OrbitBucket {α : Type*} (T : Finset α) (e : α → Fin 11)
    (s : α → ℤ) (i : Fin 11) : ℤ :=
  ∑ a ∈ T, if e a = i then s a else 0

private theorem c22OrbitBucket_bound {α : Type*} (T : Finset α) (e : α → Fin 11)
    (s : α → ℤ) (hs : ∀ a ∈ T, |s a| ≤ 1) (hT : T.card < 39916801)
    (i : Fin 11) : |c22OrbitBucket T e s i - c22OrbitBucket T e s 0| < 39916801 := by
  let D := fun a => (if e a = i then s a else 0) - (if e a = 0 then s a else 0)
  have hD (a : α) (ha : a ∈ T) : |D a| ≤ 1 := by
    dsimp only [D]
    by_cases h₁ : e a = i
    · rw [ite_eq_left h₁]
      by_cases h₂ : e a = 0
      · rw [ite_eq_left h₂]; simp
      · rw [ite_eq_right h₂, sub_zero]; exact hs a ha
    · rw [ite_eq_right h₁]
      by_cases h₂ : e a = 0
      · rw [ite_eq_left h₂, zero_sub, abs_neg]; exact hs a ha
      · rw [ite_eq_right h₂]; simp
  unfold c22OrbitBucket
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ a ∈ T, |D a| := Finset.abs_sum_le_sum_abs D T
    _ ≤ ∑ _a ∈ T, (1 : ℤ) := Finset.sum_le_sum hD
    _ = (T.card : ℤ) := by simp
    _ < 39916801 := Int.ofNat_lt.mpr hT

private theorem c22OrbitBucket_expand {α R : Type*} [CommRing R]
    (T : Finset α) (e : α → Fin 11) (s : α → ℤ) (z : R) :
    (∑ a ∈ T, (s a : R) * z ^ (e a).val) =
      ∑ i : Fin 11, (c22OrbitBucket T e s i : R) * z ^ i.val := by
  symm
  simp only [c22OrbitBucket, Int.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  calc
    _ = ∑ i : Fin 11, if e a = i then (s a : R) * z ^ i.val else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : e a = i
      · rw [ite_eq_left h, ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right h, Int.cast_zero, zero_mul]
    _ = _ := Fintype.sum_ite_eq (e a) (fun i : Fin 11 => (s a : R) * z ^ i.val)

/-- A factorial-size signed expansion vanishes in characteristic zero iff it
vanishes at all ten indicated residues. The proof requires no determinant scan. -/
theorem c22SignedAllTen_iff {K α : Type*} [Field K] [CharZero K]
    (z : K) (hz : IsPrimitiveRoot z 11) (T : Finset α) (e : α → Fin 11)
    (s : α → ℤ) (hs : ∀ a ∈ T, |s a| ≤ 1) (hT : T.card < 39916801) :
    (∑ a ∈ T, (s a : K) * z ^ (e a).val) = 0 ↔
      ∀ j : Fin 10, (∑ a ∈ T, (s a : ZMod 39916801) *
        c22OrbitRho j ^ (e a).val) = 0 := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  constructor
  · intro h j
    let p : Polynomial ℤ := ∑ a ∈ T, (s a : Polynomial ℤ) * X ^ (e a).val
    have hp : aeval z p = 0 := by
      simpa only [p, map_sum, map_mul, map_intCast, map_pow, aeval_X] using h
    have hdiv : cyclotomic 11 ℤ ∣ p := by
      rw [cyclotomic_eq_minpoly hz (by decide)]
      exact minpoly.isIntegrallyClosed_dvd (hz.isIntegral (by decide)) hp
    have hc : aeval (c22OrbitRho j) (cyclotomic 11 ℤ) = 0 := by
      rw [cyclotomic_prime]
      simpa only [map_sum, map_pow, aeval_X] using (c22OrbitRho_small j).2
    have hzero : aeval (c22OrbitRho j) p = 0 := by
      obtain ⟨r, hr⟩ := hdiv
      rw [hr, map_mul, hc, zero_mul]
    simpa only [p, map_sum, map_mul, map_intCast, map_pow, aeval_X] using hzero
  · intro h
    have hflat := c22OrbitRho_flat (c22OrbitBucket T e s)
      (c22OrbitBucket_bound T e s hs hT) (fun j => by
        rw [← c22OrbitBucket_expand T e s (c22OrbitRho j)]
        exact h j)
    have hzsum : (∑ i : Fin 11, z ^ i.val) = 0 := by
      have hc : aeval z (cyclotomic 11 ℤ) = 0 := by
        rw [cyclotomic_eq_minpoly hz (by decide), minpoly.aeval]
      rw [cyclotomic_prime] at hc
      rw [Fin.sum_univ_eq_sum_range (fun k => z ^ k) 11]
      simpa only [map_sum, map_pow, aeval_X] using hc
    rw [c22OrbitBucket_expand T e s z]
    calc
      _ = ∑ i : Fin 11, (c22OrbitBucket T e s 0 : K) * z ^ i.val := by
        exact Finset.sum_congr rfl (fun i _ => by rw [hflat i])
      _ = 0 := by rw [← Finset.mul_sum, hzsum, mul_zero]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
