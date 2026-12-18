module

public import ConductorDescent.Boundary.Shortage
import ConductorDescent.Interval.PrimeCounts
import ConductorDescent.Interval.Alphabet
import ConductorDescent.Interval.Realization
import ConductorDescent.Interval.Parameters
import Mathlib.Data.Multiset.Fintype

/-!
# Comparing two lists over a prime alphabet

If two sums agree, their multiplicities differ by a common integer at
each letter. In particular, the shorter bag is contained in the longer,
with no restriction on either length.
-/

public section

namespace ConductorDescent.Interval

open Boundary

universe u v

variable {p : ℕ} {I : Type u} {J : Type v} [Fintype I] [Fintype J]
  {A : I → ℂ} {B : J → ℂ}

private theorem same_moment {m : ℕ} (hp : 0 < p) (hm : m.Coprime p)
    (ha : IsRow p A) (hb : IsRow p B) (same : rowSum A = rowSum B) :
    (∑ x, A x ^ m) = ∑ y, B y ^ m := by
  let K := Subfield.closure (roots p)
  obtain ⟨σ, _, _, act⟩ := alphabet_powers p m hp hm
  let a : I → K := fun x => ⟨A x, Subfield.subset_closure (ha x)⟩
  let b : J → K := fun y => ⟨B y, Subfield.subset_closure (hb y)⟩
  have eq : (∑ x, a x) = ∑ y, b y := by
    apply Subtype.ext
    simpa [a, b, rowSum] using same
  have e := congrArg σ eq
  rw [map_sum, map_sum] at e
  calc
    _ = ∑ x, (σ (a x) : ℂ) := Finset.sum_congr rfl (fun x _ => (act _ (ha x)).symm)
    _ = ∑ y, (σ (b y) : ℂ) := by simpa using congrArg (fun z : K => (z : ℂ)) e
    _ = _ := Finset.sum_congr rfl (fun y _ => act _ (hb y))

/-- The discrepancy at any chosen letter is the discrepancy in length
divided by the prime. -/
theorem compare_occurrences (pp : p.Prime) (ha : IsRow p A) (hb : IsRow p B)
    (same : rowSum A = rowSum B) {z : ℂ} (hz : z ∈ roots p) :
    occurrences A z * p + Fintype.card J = occurrences B z * p + Fintype.card I := by
  let U := fun x => A x / z
  let V := fun y => B y / z
  have hu : IsRow p U := fun x => root_div (ha x) hz
  have hv : IsRow p V := fun y => root_div (hb y) hz
  have eq : rowSum U = rowSum V := by
    simp only [rowSum, U, V, div_eq_mul_inv, ← Finset.sum_mul]
    exact congrArg (· * z⁻¹) same
  have moments : (∑ i ∈ Finset.range (p - 1), ∑ x, U x ^ (i + 1)) =
      ∑ i ∈ Finset.range (p - 1), ∑ y, V y ^ (i + 1) := by
    refine Finset.sum_congr rfl (fun i hi => same_moment pp.pos ?_ hu hv eq)
    have lt := Finset.mem_range.mp hi
    exact (pp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos i) (by omega))).symm
  have occ : occurrences U 1 = occurrences A z ∧ occurrences V 1 = occurrences B z := by
    simp only [occurrences, U, V, div_eq_one_iff_eq (letter_ne_zero pp.ne_zero hz), and_self]
  apply Nat.cast_injective (R := ℂ)
  rw [← occ.1, ← occ.2, Nat.cast_add, Nat.cast_add, occurrence_moments pp hu,
    occurrence_moments pp hv, moments, add_right_comm]

/-- A shortest slice in the prime alphabet occurs in every slice with
the same sum. -/
theorem prime_containment (pp : p.Prime) {X Y : Multiset ℂ}
    (hx : AllLetters p X) (hy : AllLetters p Y) (size : X.card ≤ Y.card)
    (eq : X.sum = Y.sum) : X ≤ Y := by
  let a := fun x : X => (x : ℂ)
  let b := fun y : Y => (y : ℂ)
  have ha : IsRow p a := fun _ => hx _ Multiset.coe_mem
  have hb : IsRow p b := fun _ => hy _ Multiset.coe_mem
  have same : rowSum a = rowSum b := by
    rw [Multiset.sum_eq_sum_coe, Multiset.sum_eq_sum_coe] at eq
    exact eq
  apply Multiset.le_iff_count.mpr
  intro z
  by_cases ne : X.count z = 0
  · exact ne.trans_le (Nat.zero_le _)
  have hz := hx z (Multiset.count_pos.mp (Nat.pos_of_ne_zero ne))
  have diff := compare_occurrences pp ha hb same hz
  rw [← count_rowBag, ← count_rowBag, show rowBag a = X from Multiset.map_univ_coe X,
    show rowBag b = Y from Multiset.map_univ_coe Y, Multiset.card_coe, Multiset.card_coe] at diff
  exact Nat.le_of_mul_le_mul_right (by omega) pp.pos

end ConductorDescent.Interval
