module

public import ConductorDescent.SmallNorm.StrictProjection
public import ConductorDescent.SmallNorm.DoubleProjection
import ConductorDescent.Boundary.Slices

/-!
# A marked column at the double length

Two prescribed copies of one are in the same prime column.
If all columns have length two, their common sum is two and
every original letter is a qth root. Otherwise there is a column
of length at most one.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary Finset ConductorDescent.Interval

variable {q m : ℕ} {X : Multiset ℂ}

theorem marks_in_first (qp : q.Prime) (hm : 0 < m) (cop : q.Coprime m)
    (F : Fin q → Multiset ℂ) (form : X = columns (root (q * m) ^ m) F)
    (legal : ∀ i, AllLetters m (F i)) :
    X.count 1 = (F ⟨0, qp.pos⟩).count 1 := by
  let i : Fin q := ⟨0, qp.pos⟩
  let η := root (q * m) ^ m
  let T := fun j : Fin q => (F j).map fun z => η ^ j.val * z
  have no (j : Fin q) (ne : j ≠ i) : 1 ∉ T j := by
    intro mem
    obtain ⟨z, hz, eq⟩ := Multiset.mem_map.mp mem
    have e := congrArg (· ^ m) eq
    rw [mul_pow, legal j z hz, mul_one, one_pow, pow_right_comm] at e
    have prim : IsPrimitiveRoot η q :=
      (root_primitive _ (Nat.mul_pos qp.pos hm).ne').pow (Nat.mul_pos qp.pos hm) (mul_comm _ _)
    exact ne (Fin.ext (Nat.eq_zero_of_dvd_of_lt
      ((prim.pow_of_coprime m cop.symm).dvd_of_pow_eq_one _ e) j.isLt))
  change X = ∑ j, T j at form
  rw [form, Multiset.count_sum', sum_eq_single_of_mem i (mem_univ _)
    (fun j _ ne => Multiset.count_eq_zero.mpr (no _ ne))]
  simp [T, i]

theorem from_short_column (hm : 0 < m) (qp : q.Prime) (cop : q.Coprime m)
    (F : Fin q → Multiset ℂ) (form : X = columns (root (q * m) ^ m) F)
    (letters : ∀ i, AllLetters m (F i)) (same : ∀ i j, (F i).sum = (F j).sum)
    (short : ∃ i, (F i).card < 2) : OneCoefficient (q * m) q X := by
  have rootq : root (q * m) ^ m ∈ roots q := by
    change (root (q * m) ^ m) ^ q = 1
    rw [← pow_mul, mul_comm m q, (root_primitive _ (Nat.mul_pos qp.pos hm).ne').pow_eq_one]
  obtain ⟨i, hi⟩ := short
  have eq := projection_wave rootq form
    (fun j => equal_powers hm (letters j) (letters i) (same j i) cop)
  rcases (show (F i).card = 0 ∨ (F i).card = 1 by omega) with empty | one
  · exact .inl (by rw [eq, Multiset.card_eq_zero.mp empty]; simp)
  obtain ⟨z, hz⟩ := Multiset.card_eq_one.mp one
  refine .inr ⟨z ^ q, letter_of_dvd (dvd_mul_left m q)
    (letter_pow (letters i z (by rw [hz]; simp))), ?_⟩
  rw [eq, hz, Multiset.map_singleton, Multiset.sum_singleton]

theorem simple_marked (hm : 0 < m) (qp : q.Prime) (cop : q.Coprime m)
    (legal : AllLetters (q * m) X) (zero : X.sum = 0) (size : X.card = 2 * q)
    (marks : 2 ≤ X.count 1) (few : powerCount q 1 X < 2 * q) :
    OneCoefficient (q * m) q X := by
  obtain ⟨F, form, letters, same⟩ := split_coprime qp hm cop legal zero
  have len := (column_weight form).symm.trans size
  by_cases short : ∃ i, (F i).card < 2
  · exact from_short_column hm qp cop F form letters same short
  have rootq : root (q * m) ^ m ∈ roots q := by
    change (root (q * m) ^ m) ^ q = 1
    rw [← pow_mul, mul_comm m q, (root_primitive _ (Nat.mul_pos qp.pos hm).ne').pow_eq_one]
  push Not at short
  have two (i : Fin q) : (F i).card = 2 := by
    symm
    exact (sum_eq_sum_iff_of_le (s := univ) (f := fun _ => 2) (g := fun j => (F j).card)
      (fun j _ => short j)).mp (by rw [len, sum_const, card_univ, Fintype.card_fin,
        smul_eq_mul, mul_comm]) i (mem_univ _)
  let i : Fin q := ⟨0, qp.pos⟩
  have first : F i = Multiset.replicate 2 1 := by
    rw [marks_in_first qp hm cop F form letters] at marks
    have eq := le_antisymm (Multiset.count_le_card 1 (F i)) ((two i).trans_le marks)
    exact Multiset.eq_replicate.mpr ⟨two i, fun _ h => (Multiset.count_eq_card.mp eq _ h).symm⟩
  have all (j) : (F j).count 1 = (F j).card := by
    rw [two j]
    exact ProjectionSize.both_one hm (letters j) (two j)
      (by rw [same j i, first]; norm_num)
  have full : powerCount q 1 X = X.card := by
    unfold powerCount
    conv_rhs => rw [← Multiset.card_map (· ^ q)]
    apply Multiset.count_eq_card.mpr
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hz
    rw [form] at hw
    obtain ⟨j, _, hj⟩ := Multiset.mem_sum.mp hw
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hj
    rw [← Multiset.count_eq_card.mp (all j) _ ha, mul_one]
    exact (show ((root (q * m) ^ m) ^ j.val) ^ q = 1 from letter_pow rootq).symm
  omega

end ConductorDescent.SmallNorm
