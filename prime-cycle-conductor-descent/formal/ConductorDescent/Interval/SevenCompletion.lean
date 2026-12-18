module

public import ConductorDescent.Interval.TriangleLists
public import ConductorDescent.Boundary.Splitting
import ConductorDescent.Interval.ListCycles
import ConductorDescent.Interval.Parameters

/-!
# Completing a short slice

Adjoining the two companions of every entry puts a list of fifteenth
roots into triangles. An alternative list of the same sum can also be
completed with those companions. If that second completion is balanced,
it contains the original list whenever the original list has length
less than three.
-/

public section

namespace ConductorDescent.Interval.Triangles

open Boundary Finset

variable {X Y Z : Multiset ℂ}

theorem fifteen_split (letters : AllLetters 15 X) (zero : X.sum = 0) : Cycles 15 X := by
  apply cycles_of_two_primes (by decide : 0 < 15) (p := 3) (q := 5) _ letters zero
  intro p pp dv
  rw [show 15 = 3 * 5 by rfl] at dv
  exact (pp.dvd_mul.mp dv).imp ((Nat.prime_dvd_prime_iff_eq pp (by decide)).mp)
    ((Nat.prime_dvd_prime_iff_eq pp (by decide)).mp)

theorem complete_triangles (letters : AllLetters 15 X) :
    ∃ Z, AllLetters 15 Z ∧ Z.card = 2 * X.card ∧ (X + Z).sum = 0 ∧ Balanced (X + Z) ∧
      ∀ z ∈ Z, z ^ 3 ∈ powerImage 3 X := by
  induction X using Multiset.induction_on with
  | empty =>
    exact ⟨0, by simp [AllLetters], by simp, by simp, by simp [Balanced], by simp⟩
  | cons a X ih =>
    have ha := letters a (Multiset.mem_cons_self ..)
    obtain ⟨Z, legal, size, zero, bal, sub⟩ :=
      ih (fun _ hz => letters _ (Multiset.mem_cons_of_mem hz))
    let b := a * root 3
    let c := a * root 3 ^ 2
    have w := (root_primitive 3 (by decide)).pow_eq_one
    have low := letter_of_dvd (by decide : 3 ∣ 15) w
    have add : a ::ₘ X + (b ::ₘ c ::ₘ Z) = cycleBag 3 a + (X + Z) := by
      simp only [triangle, b, c, ← Multiset.singleton_add]
      ac_rfl
    refine ⟨b ::ₘ c ::ₘ Z, ?_, ?_, ?_, ?_, ?_⟩
    · intro z hz
      rw [Multiset.mem_cons, Multiset.mem_cons] at hz
      rcases hz with rfl | rfl | h
      · exact root_mul ha low
      · exact root_mul ha (letter_pow low)
      · exact legal z h
    · simp only [Multiset.card_cons]; omega
    · rw [add, Multiset.sum_add, zero, add_zero, cycle_sum (by decide)]
    · rw [add]
      exact (balanced_triangle (letter_ne_zero (by decide : 15 ≠ 0) ha)).add bal
    · intro z hz
      rw [Multiset.mem_cons, Multiset.mem_cons] at hz
      simp only [powerImage, Multiset.map_cons, Multiset.mem_toFinset, Multiset.mem_cons]
      rcases hz with rfl | rfl | h
      · exact .inl (by dsimp [b]; rw [mul_pow, w, mul_one])
      · exact .inl (by dsimp [c]; rw [mul_pow, pow_right_comm (root 3), w, one_pow, mul_one])
      · exact .inr (Multiset.mem_toFinset.mp (sub _ h))

theorem balanced_contained (letters : AllLetters 15 X) (small : X.card < 3)
    (left : Balanced (X + Z)) (right : Balanced (Y + Z)) : X ≤ Y := by
  apply Multiset.le_iff_count.mpr
  intro z
  by_cases mem : z ∈ X
  swap
  · rw [Multiset.count_eq_zero.mpr mem]
    exact Nat.zero_le _
  have nz := letter_ne_zero (by decide : 15 ≠ 0) (letters _ mem)
  have absent : ∃ w ∈ cycleBag 3 z, w ∉ X := by
    by_contra! h
    have nd : (cycleBag 3 z).Nodup := Multiset.Nodup.map
      (cycle_entry_injective (by decide : Nat.Prime 3) nz) univ.nodup
    have le := Multiset.card_le_card ((Multiset.le_iff_subset nd).mpr fun x hx => h x hx)
    rw [card_cycleBag] at le
    omega
  obtain ⟨w, hit, miss⟩ := absent
  have same := cycle_power (by decide) hit
  have l := left _ _ same
  have r := right _ _ same
  rw [Multiset.count_add, Multiset.count_add, Multiset.count_eq_zero.mpr miss] at l
  rw [Multiset.count_add, Multiset.count_add] at r
  omega

end ConductorDescent.Interval.Triangles
