module

public import ConductorDescent.Boundary.Shortage
import ConductorDescent.Boundary.Slices

/-!
# Multisets in prime columns

At a prime r occurring once in the alphabet order, each letter belongs
to a unique coset of the lower alphabet. Column multiplicities are
retained under recombination, including a repeated occurrence.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary Finset

variable {r m : ℕ} {η : ℂ} {X Y : Multiset ℂ} {F H : Fin r → Multiset ℂ}

/-- Place the lower multisets in successive cosets. -/
@[expose]
noncomputable def columns (η : ℂ) (F : Fin r → Multiset ℂ) : Multiset ℂ :=
  ∑ i, (F i).map fun z => η ^ i.val * z

theorem column_weight (eq : X = columns η F) : X.card = ∑ i, (F i).card :=
  weight_of_slices F (fun i => η ^ i.val) eq

theorem column_le (eq : X = columns η F) (i : Fin r) :
    (F i).map (fun z => η ^ i.val * z) ≤ X := by
  rw [eq, columns]
  exact single_le_sum (f := fun j => (F j).map fun z => η ^ j.val * z)
    (fun _ _ => zero_le) (mem_univ i)

theorem columns_mono (η : ℂ) (h : ∀ i, F i ≤ H i) : columns η F ≤ columns η H :=
  sum_le_sum fun i _ => Multiset.map_le_map (h i)

theorem scale_sum (a : ℂ) (X : Multiset ℂ) :
    (X.map fun z => a * z).sum = a * X.sum := by
  simpa only [Multiset.map_id'] using
    (Multiset.sum_map_mul_left (a := a) (s := X) (f := fun z => z))

/-- An arbitrary list of alphabet letters, without a vanishing condition,
can be put in columns. -/
theorem place_columns (rp : r.Prime) (hη : IsPrimitiveRoot η r) (cop : r.Coprime m)
    (hX : AllLetters (r * m) X) :
    ∃ F : Fin r → Multiset ℂ, X = columns η F ∧ ∀ i, AllLetters m (F i) := by
  let : NeZero r := ⟨rp.ne_zero⟩
  induction X using Multiset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp [columns, AllLetters]⟩
  | cons a X ih =>
    obtain ⟨F, eq, legal⟩ := ih fun z hz => hX z (Multiset.mem_cons.mpr (.inr hz))
    have ha : (a ^ m) ^ r = 1 := by
      rw [← pow_mul, Nat.mul_comm]
      exact hX a (Multiset.mem_cons_self _ _)
    obtain ⟨i, hi, e⟩ := (hη.pow_of_coprime m cop.symm).eq_pow_of_pow_eq_one ha
    let j : Fin r := ⟨i, hi⟩
    let z := a / η ^ j.val
    have nz := pow_ne_zero j.val (hη.ne_zero rp.ne_zero)
    have low : z ∈ roots m := by
      change (a / η ^ j.val) ^ m = 1
      rw [div_pow, pow_right_comm, e, div_self]
      exact e ▸ pow_ne_zero i (pow_ne_zero m (hη.ne_zero rp.ne_zero))
    let D := fun t : Fin r => if t = j then ({z} : Multiset ℂ) else 0
    refine ⟨fun t => D t + F t, ?_, ?_⟩
    · have added : columns η D = {a} := by
        rw [columns, sum_eq_single_of_mem j (mem_univ _)]
        · simp [D, z, mul_div_cancel₀ _ nz]
        intro t _ ne
        simp [D, ne]
      simp only [columns, Multiset.map_add, Finset.sum_add_distrib]
      rw [← columns, ← columns, added, ← eq, Multiset.singleton_add]
    intro t b mem
    rcases Multiset.mem_add.mp mem with h | h
    · by_cases same : t = j
      · have e : b = z := by simpa [D, same] using h
        exact e.symm ▸ low
      simp [D, same] at h
    exact legal t _ h

/-- Distinct columns have disjoint supports, so repetition can only
come from a repetition within one column. -/
theorem columns_nodup (rp : r.Prime) (hη : IsPrimitiveRoot η r) (cop : r.Coprime m)
    (eq : X = columns η F) (legal : ∀ i, AllLetters m (F i)) (nd : ∀ i, (F i).Nodup) :
    X.Nodup := by
  let D := fun i : Fin r => (F i).map fun z => η ^ i.val * z
  have dis (i j : Fin r) (z : ℂ) (hi : z ∈ D i) (hj : z ∈ D j) : i = j := by
    have powered (s : Fin r) (h : z ∈ D s) : z ^ m = (η ^ m) ^ s.val := by
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp h
      rw [mul_pow, legal s x hx, mul_one, pow_right_comm]
    exact Fin.ext ((hη.pow_of_coprime m cop.symm).pow_inj i.isLt j.isLt
      ((powered i hi).symm.trans (powered j hj)))
  apply Multiset.nodup_iff_count_le_one.mpr
  intro z
  rw [eq, columns, Multiset.count_sum']
  change ∑ i, (D i).count z ≤ 1
  by_cases hit : ∃ i, z ∈ D i
  · obtain ⟨i, hi⟩ := hit
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · exact Multiset.nodup_iff_count_le_one.mp ((nd i).map (mul_right_injective₀
        (pow_ne_zero _ (hη.ne_zero rp.ne_zero)))) _
    exact fun j _ ne => Multiset.count_eq_zero.mpr fun hz => ne (dis j i z hz hi)
  rw [sum_eq_zero (fun i _ => Multiset.count_eq_zero.mpr fun hz => hit ⟨i, hz⟩)]
  exact zero_le_one

end ConductorDescent.SmallNorm
