module

public import ConductorDescent.Boundary.Splitting
import ConductorDescent.SmallNorm.EqualPowers
import ConductorDescent.Interval.PowerImages
import Mathlib.Data.Nat.GCD.BigOperators

/-!
# Separating a small number of cosets

Choose a step e divisible by the projection modulus so that 1 + je
are units at the alphabet. The successive differences of the power
sums eliminate one nonidentity label at a time. This recovers the
sum on the base coset without a bound on the alphabet order.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary Finset

variable {k : ℕ} {X : Multiset ℂ}

private theorem admissible {d n : ℕ} (ho : Odd k) (nd : d ≠ 0)
    (bound : ∀ p : ℕ, p.Prime → Odd p → ¬ p ∣ d → n + 2 ≤ p) :
    ∃ m : ℕ, m.Coprime k ∧ ∀ j : ℕ, j ≤ n → (1 + d * m * j).Coprime k := by
  let H := k.primeFactors.filter (fun p => ¬ p ∣ d)
  let h := ∏ p ∈ H, p
  have cop : Nat.Coprime d h := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    have mem := mem_filter.mp hp
    exact ((Nat.prime_of_mem_primeFactors mem.1).coprime_iff_not_dvd.mpr mem.2).symm
  obtain ⟨e, e0, e1⟩ := Nat.chineseRemainder (cop.pow_left 2) d 1
  obtain ⟨m, rfl⟩ := (e0.dvd_iff (dvd_pow_self d (by decide : 2 ≠ 0))).mpr dvd_rfl
  have small : m ≡ 1 [MOD d] := by
    apply Nat.ModEq.mul_left_cancel' (nd)
    rw [mul_one, ← sq]
    exact e0
  have high (p : ℕ) (pp : p.Prime) (pd : p ∣ k) (ne : ¬ p ∣ d) : p ∣ h :=
    dvd_prod_of_mem (fun x => x) (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨pp, pd, ho.pos.ne'⟩, ne⟩)
  refine ⟨m, Nat.Coprime.symm (Nat.coprime_of_dvd ?_), fun j hj =>
    Nat.Coprime.symm (Nat.coprime_of_dvd ?_)⟩
  · intro p pp pd pm
    by_cases dv : p ∣ d
    · exact pp.not_dvd_one ((small.dvd_iff dv).mp pm)
    exact pp.not_dvd_one ((e1.dvd_iff (high p pp pd dv)).mp (dvd_mul_of_dvd_right pm d))
  intro p pp pd hit
  by_cases dv : p ∣ d
  · exact pp.not_dvd_one ((Nat.dvd_add_iff_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dv m) j)).mpr hit)
  have large := bound p pp (ho.of_dvd_nat pd) dv
  have div := (((e1.mul_right j).add_left 1).dvd_iff (high p pp pd dv)).mp hit
  have := Nat.le_of_dvd (by omega : 0 < 1 + 1 * j) div
  omega

/-- Interpolate at one, eliminating the other labels one at a time. -/
theorem eliminate (X : Multiset ℂ) (v : ℂ → ℂ) (S : Finset ℂ)
    (c : ℂ → ℂ) (support : ∀ z ∈ X, c z ≠ 0 → v z ≠ 1 → v z ∈ S)
    (moments : ∀ j : ℕ, j ≤ S.card → (X.map (fun z => c z * v z ^ j)).sum = 0) :
    (X.map (fun z => if v z = 1 then c z else 0)).sum = 0 := by
  induction S using Finset.induction_on generalizing c with
  | empty =>
    have eq : X.map (fun z => if v z = 1 then c z else 0) = X.map c := by
      apply Multiset.map_congr rfl
      intro z hz
      split
      · rfl
      rename_i ne
      exact (by_contra fun h => notMem_empty _ (support z hz (Ne.symm h) ne))
    rw [eq]
    simpa using moments 0 (by omega)
  | @insert a S ha ih =>
    rw [card_insert_of_notMem ha] at moments
    by_cases one : a = 1
    · exact ih c (fun z hz nz ne =>
        (mem_insert.mp (support z hz nz ne)).resolve_left (fun h => ne (h.trans one)))
        (fun j hj => moments j (by omega))
    let d := fun z => (v z - a) * c z
    have sub (z) (hz : z ∈ X) (nz : d z ≠ 0) (ne : v z ≠ 1) : v z ∈ S := by
      have h : c z ≠ 0 := fun e => nz (by simp [d, e])
      exact (mem_insert.mp (support z hz h ne)).resolve_left (fun e => nz (by simp [d, e]))
    have next (j : ℕ) (hj : j ≤ S.card) :
        (X.map (fun z => d z * v z ^ j)).sum = 0 := by
      have eq (z : ℂ) : d z * v z ^ j = c z * v z ^ (j + 1) - a * (c z * v z ^ j) := by
        unfold d
        ring
      simp only [eq, Multiset.sum_map_sub, Multiset.sum_map_mul_left,
        moments (j + 1) (by omega), moments j (by omega), mul_zero, sub_self]
    have step := ih d sub next
    have point (z) : (if v z = 1 then d z else 0) =
        (1 - a) * (if v z = 1 then c z else 0) := by
      split <;> simp [d, *]
    simp only [point, Multiset.sum_map_mul_left] at step
    exact (mul_eq_zero.mp step).resolve_left (sub_ne_zero.mpr (Ne.symm one))

private theorem isolate {d n : ℕ} (ho : Odd k) (letters : AllLetters k X) (zero : X.sum = 0)
    (powers : ∃ m : ℕ, m.Coprime k ∧ ∀ j : ℕ, j ≤ n → (1 + d * m * j).Coprime k)
    {a : ℂ} (ha : a ∈ roots k) (S : Finset ℂ) (few : S.card ≤ n)
    (cover : ∀ z ∈ X, z ^ d ≠ a → z ^ d ∈ S) :
    (X.map (fun z => if z ^ d = a then z else 0)).sum = 0 := by
  obtain ⟨m, unit, many⟩ := powers
  let T := S.image (fun b => (b / a) ^ m)
  let v := fun z : ℂ => (z ^ d / a) ^ m
  have changeLabel (z) (hz : z ∈ X) : v z = 1 ↔ z ^ d = a := by
    have legal : z ^ d / a ∈ roots k := by
      rw [div_eq_mul_inv, ← star_eq_inv ho.pos.ne' ha]
      exact letter_product_star (letter_pow (letters z hz)) ha
    exact ⟨fun h => (div_eq_one_iff_eq (letter_ne_zero ho.pos.ne' ha)).mp
      (Interval.coprime_roots unit h legal), fun h => by
        simp [v, h, div_self (letter_ne_zero ho.pos.ne' ha)]⟩
  have eq : X.map (fun z => if z ^ d = a then z else 0) =
      X.map (fun z => if v z = 1 then z else 0) :=
    Multiset.map_congr rfl fun z hz => by simp only [changeLabel z hz]
  rw [eq]
  apply eliminate X v T (fun z => z)
  · exact fun z hz _ ne => mem_image.mpr ⟨_, cover z hz (mt (changeLabel z hz).mpr ne), rfl⟩
  intro j hj
  have size : T.card ≤ n := card_image_le.trans few
  have vanish := equal_powers ho.pos letters (Y := 0) (by simp [AllLetters])
    (by simpa using zero) (many j (hj.trans size))
  simp only [pow_add, pow_one, pow_mul, Multiset.map_zero, Multiset.sum_zero] at vanish
  simp only [v, div_eq_mul_inv, mul_pow, ← mul_assoc, Multiset.sum_map_mul_right, vanish, zero_mul]

/-- The step divided by 105 remains coprime to the alphabet. -/
theorem ten_powers (ho : Odd k) :
    ∃ m : ℕ, m.Coprime k ∧ ∀ j : ℕ, j ≤ 9 → (1 + 105 * m * j).Coprime k := by
  apply admissible ho (by decide)
  intro p pp od dv
  have three := odd_ge_three pp od
  by_contra! lt
  have test : ∀ i : Fin 11, i.val.Prime → 3 ≤ i.val → i.val ∣ 105 := by decide
  exact dv (test ⟨p, lt⟩ pp three)

theorem base_coset_zero (ho : Odd k) (letters : AllLetters k X) (zero : X.sum = 0)
    (few : (powerImage 105 X).card ≤ 9) :
    (X.map (fun z => if z ^ 105 = 1 then z else 0)).sum = 0 := by
  apply isolate ho letters zero (ten_powers ho) (by exact one_pow k) (powerImage 105 X) few
    (fun z hz _ => Multiset.mem_toFinset.mpr (Multiset.mem_map_of_mem _ hz))

/-- There are enough admissible powers to isolate any of six labels
modulo the group of fifteenth roots. -/
theorem fifteen_coset_zero (ho : Odd k) (letters : AllLetters k X) (zero : X.sum = 0)
    (few : (powerImage 15 X).card ≤ 6) (a : ℂ) :
    (X.map (fun z => if z ^ 15 = a then z else 0)).sum = 0 := by
  by_cases hit : a ∈ powerImage 15 X
  · have ha : a ∈ roots k := by
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hit)
      exact letter_pow (letters z hz)
    have big (p : ℕ) (pp : p.Prime) (od : Odd p) (ne : ¬ p ∣ 15) : 5 + 2 ≤ p := by
      have three := odd_ge_three pp od
      by_contra! lt
      have test : ∀ i : Fin 7, i.val.Prime → 3 ≤ i.val → i.val ∣ 15 := by decide
      exact ne (test ⟨p, lt⟩ pp three)
    exact isolate ho letters zero (admissible ho (by decide) big) ha
      ((powerImage 15 X).erase a) (by rw [card_erase_of_mem hit]; omega)
      (fun z hz ne => mem_erase.mpr ⟨ne, Multiset.mem_toFinset.mpr
        (Multiset.mem_map_of_mem _ hz)⟩)
  have eq : X.map (fun z => if z ^ 15 = a then z else 0) = X.map (fun _ => (0 : ℂ)) := by
    apply Multiset.map_congr rfl
    intro z hz
    exact ite_eq_right (fun e => hit (Multiset.mem_toFinset.mpr
      (Multiset.mem_map.mpr ⟨z, hz, e⟩)))
  rw [eq]
  simp

end ConductorDescent.SmallNorm
