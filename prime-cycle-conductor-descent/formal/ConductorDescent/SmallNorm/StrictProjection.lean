module

public import ConductorDescent.SmallNorm.PrimeProjection
import ConductorDescent.Boundary.Slices

/-!
# The single projected coefficient below the double length

Let q be an odd prime. For a vanishing list of fewer than 2q letters
of odd order, the sum of the qth powers is zero or q times a letter.
In a repeated layer at most one sublist can have a nonzero coefficient.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary Finset

variable {k m q : ℕ} {X : Multiset ℂ}

/-- At most one letter remains after division by the prime. -/
@[expose]
def OneCoefficient (k q : ℕ) (X : Multiset ℂ) : Prop :=
  (X.map (· ^ q)).sum = 0 ∨
    ∃ z ∈ roots k, (X.map (· ^ q)).sum = (q : ℂ) * z

theorem OneCoefficient.lift (h : OneCoefficient m q X) (dv : m ∣ k) : OneCoefficient k q X := by
  rcases h with hz | ⟨z, hz, eq⟩
  · exact .inl hz
  exact .inr ⟨z, letter_of_dvd dv hz, eq⟩

private theorem simple_strict (hm : 0 < m) (qp : q.Prime) (cop : q.Coprime m)
    (legal : AllLetters (q * m) X) (zero : X.sum = 0) (small : X.card < 2 * q) :
    OneCoefficient (q * m) q X := by
  obtain ⟨Y, form, letters, equal⟩ := split_coprime qp hm cop legal zero
  have sums (i j) : ((Y i).map (· ^ q)).sum = ((Y j).map (· ^ q)).sum :=
    equal_powers hm (letters i) (letters j) (equal i j) cop
  have len : (∑ i, (Y i).card) < 2 * q := (column_weight form).symm.trans_lt small
  obtain ⟨i, hi⟩ : ∃ i, (Y i).card < 2 := by
    by_contra! large
    exact len.not_ge (by simpa [mul_comm] using sum_le_sum (s := univ) (fun i _ => large i))
  have rootq : root (q * m) ^ m ∈ roots q := by
    change (root (q * m) ^ m) ^ q = 1
    rw [← pow_mul, mul_comm m q, (root_primitive _ (Nat.mul_pos qp.pos hm).ne').pow_eq_one]
  have eq := projection_wave rootq form (fun j => sums j i)
  rcases (show (Y i).card = 0 ∨ (Y i).card = 1 by omega) with empty | one
  · exact .inl (by rw [eq, Multiset.card_eq_zero.mp empty]; simp)
  obtain ⟨z, hz⟩ := Multiset.card_eq_one.mp one
  refine .inr ⟨z ^ q, letter_of_dvd (dvd_mul_left m q)
    (letter_pow (letters i z (by rw [hz]; simp))), ?_⟩
  rw [eq, hz, Multiset.map_singleton, Multiset.sum_singleton]

private theorem repeated_strict (ho : Odd (q * m)) (qp : q.Prime) (low : 3 ≤ q)
    (Y : Fin q → Multiset ℂ) (form : X = columns (root (q * m)) Y)
    (letters : ∀ i, AllLetters m (Y i)) (van : ∀ i, (Y i).sum = 0)
    (small : X.card < 2 * q) (one : ∀ i, OneCoefficient m q (Y i)) :
    OneCoefficient (q * m) q X := by
  let F (i : Fin q) := ((Y i).map (· ^ q)).sum
  let η := root (q * m)
  have sum : (X.map (· ^ q)).sum = ∑ i : Fin q, (η ^ i.val) ^ q * F i := by
    let P : Multiset ℂ →+ ℂ :=
      ⟨⟨fun W => (W.map (· ^ q)).sum, by simp⟩, by simp⟩
    change P X = _
    rw [form, columns, map_sum]
    exact sum_congr rfl fun i _ => scaled_projection _ _ _
  by_cases hit : ∃ i, F i ≠ 0
  swap
  · push Not at hit
    exact .inl (by simp [sum, hit])
  obtain ⟨i, hi⟩ := hit
  have mo := ho.of_dvd_nat (dvd_mul_left m q)
  have len := (column_weight form).symm.trans_lt small
  have active (j) (hj : F j ≠ 0) : q ≤ (Y j).card := by
    have cap : (Y j).card ≤ ∑ l, (Y l).card :=
      single_le_sum (f := fun x => (Y x).card) (fun _ _ => Nat.zero_le _) (mem_univ j)
    have := (prime_projection mo qp low (letters j) (van j) (by omega)).start hj
    omega
  have away (j : Fin q) (ne : j ≠ i) : F j = 0 := by
    by_contra bad
    have bound : (Y j).card ≤ ∑ l ∈ univ.erase i, (Y l).card :=
      single_le_sum (f := fun x => (Y x).card) (fun _ _ => Nat.zero_le _)
        (mem_erase.mpr ⟨ne, mem_univ _⟩)
    rw [← add_sum_erase _ _ (mem_univ i)] at len
    have := active i hi
    have := active j bad
    omega
  obtain ⟨a, ha, eq⟩ := (one i).resolve_left hi
  have rootk : (η ^ i.val) ^ q ∈ roots (q * m) :=
    letter_pow (letter_pow (root_primitive _ ho.pos.ne').pow_eq_one)
  have mem := letter_of_dvd (dvd_mul_left m q) ha
  refine .inr ⟨(η ^ i.val) ^ q * a, ?_, ?_⟩
  · change (_ * a) ^ (q * m) = 1
    rw [mul_pow, show ((η ^ i.val) ^ q) ^ (q * m) = 1 from rootk, mem, mul_one]
  rw [sum, sum_eq_single_of_mem i (mem_univ _) (fun j _ ne => by rw [away j ne, mul_zero])]
  change _ * ((Y i).map (· ^ q)).sum = _
  rw [eq, mul_left_comm]

theorem strict_projection (ho : Odd k) (qp : q.Prime) (low : 3 ≤ q)
    (legal : AllLetters k X) (zero : X.sum = 0) (small : X.card < 2 * q) :
    OneCoefficient k q X := by
  induction k using Nat.strong_induction_on generalizing X with
  | ind k ih =>
    by_cases dv : q ∣ k
    swap
    · have van := equal_powers ho.pos legal (Y := 0) (by simp [AllLetters])
        (by simpa using zero) (qp.coprime_iff_not_dvd.mpr dv)
      exact .inl (by simpa using van)
    obtain ⟨m, rfl⟩ := dv
    have mo := ho.of_dvd_nat (dvd_mul_left m q)
    by_cases rep : q ∣ m
    swap
    · exact simple_strict mo.pos qp (qp.coprime_iff_not_dvd.mpr rep) legal zero small
    obtain ⟨Y, form, letters, van⟩ := split_repeated qp mo.pos rep legal zero
    apply repeated_strict ho qp low Y form letters van small
    intro i
    have cap := (Multiset.card_le_card (column_le (F := Y) form i)).trans_lt small
    rw [Multiset.card_map] at cap
    exact ih m (by simpa using Nat.mul_lt_mul_of_pos_right qp.one_lt mo.pos) mo
      (letters i) (van i) cap

end ConductorDescent.SmallNorm
