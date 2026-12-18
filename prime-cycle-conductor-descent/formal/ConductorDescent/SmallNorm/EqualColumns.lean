module

public import ConductorDescent.SmallNorm.Columns
import ConductorDescent.SmallNorm.EqualPowers
import ConductorDescent.Interval.PrimeCounts

/-!
# Comparing two column decompositions

Every unit exponent on the upper prime can be chosen to fix the
lower alphabet. Fourier inversion at the nonzero frequencies then
gives the same difference between column sums at each index.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary Finset

variable {r m : ℕ} {η : ℂ} {X Y : Multiset ℂ} {F H : Fin r → Multiset ℂ}

private theorem column_moment (eq : X = columns η F) (legal : ∀ i, AllLetters m (F i))
    {u : ℕ} (fixed : u ≡ 1 [MOD m]) :
    (X.map (· ^ u)).sum = ∑ i, (F i).sum * (η ^ u) ^ i.val := by
  let p := Multiset.mapAddMonoidHom (fun z : ℂ => z ^ u)
  let h := (Multiset.sumAddMonoidHom : Multiset ℂ →+ ℂ).comp p
  change h X = _
  rw [eq, columns, map_sum]
  apply sum_congr rfl
  intro i _
  change (((F i).map fun z => η ^ i.val * z).map (· ^ u)).sum = _
  rw [Multiset.map_map, mul_comm (F i).sum, ← scale_sum]
  apply congrArg Multiset.sum
  exact Multiset.map_congr rfl fun z hz => by
    rw [Function.comp_apply, mul_pow, pow_right_comm, pow_eq_pow_of_modEq fixed (legal i z hz),
      pow_one]

private theorem constant (rp : r.Prime) (hη : IsPrimitiveRoot η r)
    (c : Fin r → ℂ) (away : ∀ t : ℕ, 0 < t → t < r → ∑ i, c i * (η ^ t) ^ i.val = 0) :
    ∀ i j, c i = c j := by
  have h (i : Fin r) : η ^ i.val ∈ roots r := letter_pow hη.pow_eq_one
  have value (j : Fin r) : c j * r = ∑ i, c i := by
    let f := fun t : ℕ => (∑ i, c i * (η ^ t) ^ i.val) * star (η ^ j.val) ^ t
    have sum : ∑ t ∈ range r, f t = ∑ i, c i := by
      rw [sum_eq_single_of_mem 0 (mem_range.mpr rp.pos)]
      · simp [f]
      intro t ht ne
      unfold f
      rw [away t (Nat.pos_of_ne_zero ne) (mem_range.mp ht), zero_mul]
    have delta (i : Fin r) : η ^ i.val * star (η ^ j.val) = 1 ↔ i = j := by
      rw [star_eq_inv rp.ne_zero (h j), ← div_eq_mul_inv,
        div_eq_one_iff_eq (letter_ne_zero rp.ne_zero (h j))]
      exact ⟨fun e => Fin.ext (hη.pow_inj i.isLt j.isLt e), fun e => by rw [e]⟩
    have expand (t : ℕ) :
        f t = ∑ i, c i * (η ^ i.val * star (η ^ j.val)) ^ t := by
      unfold f
      rw [sum_mul]
      exact sum_congr rfl fun i _ => by rw [mul_assoc, mul_pow, pow_right_comm η i.val]
    rw [← sum]
    simp only [expand]
    rw [sum_comm]
    simp only [← Finset.mul_sum, Interval.letter_sum (letter_product_star (h _) (h j)),
      delta, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
  exact fun i j => mul_right_cancel₀ (Nat.cast_ne_zero.mpr rp.ne_zero)
    ((value i).trans (value j).symm)

/-- In two multisets of the same sum, the difference between the corresponding
column sums is independent of the index. -/
theorem equal_columns (rp : r.Prime) (hm : 0 < m) (hη : IsPrimitiveRoot η r)
    (cop : r.Coprime m) (hX : AllLetters (r * m) X) (hY : AllLetters (r * m) Y)
    (same : X.sum = Y.sum) (form : X = columns η F) (shape : Y = columns η H)
    (l : ∀ i, AllLetters m (F i)) (s : ∀ i, AllLetters m (H i)) :
    ∀ i j, (F i).sum - (H i).sum = (F j).sum - (H j).sum := by
  apply constant rp hη (fun i => (F i).sum - (H i).sum)
  intro t ht lt
  let u := Nat.chineseRemainder cop.symm 1 t
  have cm : u.val.Coprime m := u.property.1.gcd_eq.trans (Nat.gcd_one_left _)
  have ct := (rp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ht lt)).symm
  have cr : u.val.Coprime r := u.property.2.gcd_eq.trans ct
  have eq := equal_powers (Nat.mul_pos rp.pos hm) hX hY same (cr.mul_right cm)
  rw [column_moment form l u.property.1, column_moment shape s u.property.1,
    pow_eq_pow_of_modEq u.property.2 hη.pow_eq_one] at eq
  simp only [sub_mul, sum_sub_distrib, sub_eq_zero, eq]

end ConductorDescent.SmallNorm
