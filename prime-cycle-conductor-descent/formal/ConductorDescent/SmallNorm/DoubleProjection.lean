module

import ConductorDescent.SmallNorm.PrimeProjection
public import ConductorDescent.Interval.LagCounts
import ConductorDescent.Boundary.Slices

/-!
# Projection at the exact double length

A vanishing list of length 2q has a special case in the projection
inequality. If strictly more than half the letters have qth power one
but not all of them do, this case cannot occur. In equal columns of
length two, a column of two ones would force every column to consist
of ones. At a repeated prime the first column already contains all of
the specified letters.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary Finset ConductorDescent.Interval

variable {q m k : ℕ} {X : Multiset ℂ}

theorem ProjectionSize.both_one (hm : 0 < m) (legal : AllLetters m X)
    (two : X.card = 2) (value : X.sum = 2) : X.count 1 = 2 := by
  obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.mp two
  rw [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at value
  have unit : ‖a‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (legal a (by simp)) hm.ne'
  have other : ‖b‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (legal b (by simp)) hm.ne'
  have re : a.re = 1 := by
    have e := congrArg Complex.re value
    norm_num at e
    linarith [Complex.re_le_norm a, Complex.re_le_norm b]
  have im : a.im = 0 := by
    have norm := Complex.normSq_eq_norm_sq a
    rw [Complex.normSq_apply, re, unit] at norm
    nlinarith
  have one : a = 1 := Complex.ext re im
  have next : b = 1 := by linear_combination value - one
  rw [one, next]
  simp

private theorem short_projection_column (hm : 0 < m) (F : Fin q → Multiset ℂ)
    (legal : ∀ i, AllLetters m (F i)) (same : ∀ i j, (F i).sum = (F j).sum)
    (size : (∑ i, (F i).card) = 2 * q)
    (many : q < ∑ i, (F i).count 1) (few : (∑ i, (F i).count 1) < 2 * q) :
    ∃ i, (F i).card ≤ 1 := by
  by_contra! large
  have two (i : Fin q) : (F i).card = 2 := by
    symm
    refine (sum_eq_sum_iff_of_le (s := univ) (f := fun _ => 2)
      (g := fun j => (F j).card) (fun j _ => large j)).mp ?_ i (mem_univ _)
    rw [size, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  obtain ⟨i, hi⟩ : ∃ i, 1 < (F i).count 1 := by
    by_contra! small
    exact many.not_ge (by simpa using sum_le_sum (s := univ) (fun i _ => small i))
  have count : (F i).count 1 = (F i).card := by
    have := Multiset.count_le_card 1 (F i)
    have := two i
    omega
  have one : F i = Multiset.replicate 2 1 :=
    Multiset.eq_replicate.mpr ⟨two i, fun _ h => (Multiset.count_eq_card.mp count _ h).symm⟩
  have all (j : Fin q) : (F j).count 1 = 2 :=
    ProjectionSize.both_one hm (legal j) (two j) (by rw [same j i, one]; norm_num)
  simp only [all, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at few
  omega

private theorem simple_double (ho : Odd m) (qp : q.Prime) (cop : q.Coprime m)
    (legal : AllLetters (q * m) X) (zero : X.sum = 0)
    (size : X.card = 2 * q) (many : q < powerCount q 1 X) (few : powerCount q 1 X < 2 * q) :
    ‖(X.map (· ^ q)).sum‖ ≤ q := by
  obtain ⟨F, form, letters, eq⟩ := split_coprime qp ho.pos cop legal zero
  let Y := fun i => (F i).map (· ^ q)
  have letter : (root (q * m) ^ m) ^ q = 1 := by
    rw [← pow_mul, mul_comm m q, (root_primitive _ (Nat.mul_pos qp.pos ho.pos).ne').pow_eq_one]
  have parts : X.map (· ^ q) = ∑ i, Y i := by
    let h : Multiset ℂ →+ Multiset ℂ :=
      ⟨⟨fun T => T.map (· ^ q), by simp⟩, by simp⟩
    change h X = _
    rw [form, map_sum]
    refine sum_congr rfl fun i _ => ?_
    change ((F i).map _).map (· ^ q) = _
    simp only [Multiset.map_map, Function.comp_def, mul_pow,
      show ((root (q * m) ^ m) ^ i.val) ^ q = 1 from letter_pow letter, one_mul]
    rfl
  have sub (i) : AllLetters m (Y i) := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hz
    exact letter_pow (letters _ _ hx)
  have same (i j) : (Y i).sum = (Y j).sum :=
    equal_powers ho.pos (letters i) (letters j) (eq i j) cop
  have count : powerCount q 1 X = ∑ i, (Y i).count 1 := by
    rw [powerCount, parts, Multiset.count_sum']
  rw [count] at many few
  have length : (∑ i, (Y i).card) = 2 * q := by
    simpa only [Y, Multiset.card_map] using (column_weight form).symm.trans size
  obtain ⟨i, hi⟩ := short_projection_column ho.pos Y sub same length many few
  rw [projection_wave letter form (fun j => same j i), norm_mul, Complex.norm_natCast]
  apply mul_le_of_le_one_right (Nat.cast_nonneg _)
  change ‖(Y i).sum‖ ≤ 1
  rcases (show (Y i).card = 0 ∨ (Y i).card = 1 by omega) with nil | single
  · simp [Multiset.card_eq_zero.mp nil]
  obtain ⟨z, hz⟩ := Multiset.card_eq_one.mp single
  have unit := Complex.norm_eq_one_of_pow_eq_one (sub i z (by rw [hz]; simp)) ho.pos.ne'
  rw [hz, Multiset.sum_singleton, unit]

theorem ProjectionSize.big_column (hm : 0 < m) (qp : q.Prime) (dv : q ∣ m)
    (legal : AllLetters (q * m) X) (zero : X.sum = 0) :
    ∃ Y Z, X = Y + Z ∧ AllLetters m Y ∧ Y.sum = 0 ∧ powerCount q 1 Z = 0 := by
  obtain ⟨F, form, letters, van⟩ := split_repeated qp hm dv legal zero
  let i : Fin q := ⟨0, qp.pos⟩
  let η := root (q * m)
  let T := fun j : Fin q => (F j).map fun z => η ^ j.val * z
  refine ⟨F i, ∑ j ∈ univ.erase i, T j, ?_, letters i, van i, ?_⟩
  · change X = ∑ j, T j at form
    rw [form, ← add_sum_erase _ T (mem_univ i)]
    simp [T, i]
  let P : Multiset ℂ →+ ℕ := ⟨⟨powerCount q 1, by simp [powerCount]⟩, powerCount_add q 1⟩
  change P (∑ j ∈ univ.erase i, T j) = 0
  rw [map_sum]
  refine sum_eq_zero fun j hj => Multiset.count_eq_zero.mpr ?_
  intro hit
  obtain ⟨y, hy, pow⟩ := Multiset.mem_map.mp hit
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
  have e : (η ^ j.val * x) ^ m = 1 := letter_of_dvd dv pow
  rw [mul_pow, letters j _ hx, mul_one, pow_right_comm] at e
  have prim : IsPrimitiveRoot (η ^ m) q :=
    (root_primitive _ (Nat.mul_pos qp.pos hm).ne').pow (Nat.mul_pos qp.pos hm) (mul_comm _ _)
  exact (mem_erase.mp hj).1 (Fin.ext
    (Nat.eq_zero_of_dvd_of_lt (prim.dvd_of_pow_eq_one _ e) j.isLt))

/-- At the double length the same upper bound holds when a strict
majority but not all letters are qth roots. -/
theorem dense_projection (ho : Odd k) (qp : q.Prime) (low : 3 ≤ q)
    (legal : AllLetters k X) (zero : X.sum = 0)
    (size : X.card = 2 * q) (many : q < powerCount q 1 X) (few : powerCount q 1 X < 2 * q) :
    ‖(X.map (· ^ q)).sum‖ ≤ q := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases dv : q ∣ k
    swap
    · have van := equal_powers ho.pos legal (Y := 0) (by simp [AllLetters])
        (by simpa using zero) (qp.coprime_iff_not_dvd.mpr dv)
      simp only [Multiset.map_zero, Multiset.sum_zero] at van
      simp [van]
    obtain ⟨m, rfl⟩ := dv
    have mo := ho.of_dvd_nat (dvd_mul_left m q)
    by_cases rep : q ∣ m
    swap
    · exact simple_double mo qp (qp.coprime_iff_not_dvd.mpr rep) legal zero size many few
    obtain ⟨Y, Z, eq, sub, van, none⟩ := ProjectionSize.big_column mo.pos qp rep legal zero
    by_cases nil : Z = 0
    · rw [nil, add_zero] at eq
      rw [← eq] at sub
      exact ih m (by simpa using Nat.mul_lt_mul_of_pos_right qp.one_lt mo.pos) mo sub
    have rest : AllLetters (q * m) Z :=
      fun z hz => legal z (by rw [eq]; exact Multiset.mem_add.mpr (.inr hz))
    rw [eq, Multiset.sum_add, van, zero_add] at zero
    rw [eq, powerCount_add, none] at many
    rw [eq, Multiset.card_add] at size
    have := powerCount_le q 1 Y
    have := Multiset.card_pos.mpr nil
    have start := (prime_projection ho qp low rest zero (by omega)).start
    have dead : (Z.map (· ^ q)).sum = 0 := by by_contra e; have := start e; omega
    rw [eq, Multiset.map_add, Multiset.sum_add, dead, add_zero]
    exact (prime_projection mo qp low sub van (by omega)).bound (by omega)

end ConductorDescent.SmallNorm
