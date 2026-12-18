module

public import ConductorDescent.ShortSums.Moments
import ConductorDescent.Boundary.Roots
import Mathlib.Algebra.Group.TypeTags.Finite

/-!
# Nonconstant projected positions in both moment identities

Put the constant term at zero and both other exponents at one on the
two-element quotient. The two values of the fixed word are the nontrivial
cube roots. Its conjugate is the word with the two letters interchanged.
-/

public section

namespace ConductorDescent.Examples

open Boundary

private abbrev Two := Multiplicative (ZMod 2)
private abbrev oneStep : Two := Multiplicative.ofAdd 1
private def place (j : Fin 3) : Two := if j = 0 then 1 else oneStep
private noncomputable def fixedWord (x : Two) : ℂ :=
  if x = 1 then root 3 else root 3 ^ 2

private theorem relation : 1 + root 3 + root 3 ^ 2 = 0 := by
  simpa [Finset.sum_range_succ] using (root_primitive 3 (by decide)).geom_sum_eq_zero (by decide)

private theorem word_sum : rowSum fixedWord = -1 := by
  rw [rowSum, ← Equiv.sum_comp Multiplicative.ofAdd]
  change (∑ i : Fin 2, fixedWord (Multiplicative.ofAdd i)) = _
  rw [Fin.sum_univ_two]
  change root 3 + root 3 ^ 2 = -1
  linear_combination relation

private theorem word_letters (x : Two) : fixedWord x = 0 ∨ fixedWord x ∈ roots 3 := by
  have h := (root_primitive 3 (by decide)).pow_eq_one
  right
  unfold fixedWord
  split
  · exact h
  · exact letter_pow h

private theorem fixed_conj (x : Two) : fixedWord x + star (fixedWord x) = -1 := by
  have u : star (root 3) = root 3 ^ 2 := by
    have h := (root_primitive 3 (by decide)).pow_eq_one
    rw [star_eq_inv (by decide : 3 ≠ 0) h]
    exact inv_eq_of_mul_eq_one_right (by rw [← pow_succ']; exact h)
  have v : star (root 3 ^ 2) = root 3 := by rw [← u, star_star]
  have e : root 3 + root 3 ^ 2 = -1 := by linear_combination relation
  unfold fixedWord
  split
  · rwa [u]
  · rwa [v, add_comm]

private theorem difference_word (F : Two → ℂ) (t : Two) :
    cycleCrossing (root 3) place F t = star (F t) - star (F (oneStep * t)) := by
  rw [cycleCrossing, Fin.sum_univ_three]
  simp only [place, Fin.val_zero, pow_zero, one_mul, ite_true,
    show (1 : Fin 3) ≠ 0 from by decide, show (2 : Fin 3) ≠ 0 from by decide, ite_false]
  change star (F t) + root 3 ^ 1 * star (F (oneStep * t)) +
    root 3 ^ 2 * star (F (oneStep * t)) = _
  rw [pow_one]
  linear_combination star (F (oneStep * t)) * relation

private theorem cancel_both (t : Two) :
    cycleCrossing (root 3) place fixedWord t +
      cycleCrossing (root 3) place (fun x => star (fixedWord x)) t = 0 := by
  rw [difference_word, difference_word, star_star, star_star]
  linear_combination fixed_conj t - fixed_conj (oneStep * t)

/-- The quotient is onto and the positions project to both points. -/
theorem moments_at_two :
    ∃ u : (Fin 3 → ZMod 2), u 0 = 0 ∧ u 1 = 1 ∧ u 2 = 1 ∧
      (∃ c, ∀ j, u j + u j = c) ∧ (∃ c, ∀ j, u j - u (-j) = c) := by
  let H : Two → ℂ := fun x => star (fixedWord x)
  have hH (x : Two) : H x = 0 ∨ H x ∈ roots 3 := by
    rcases word_letters x with e | e
    · left
      simp [H, e]
    · right
      change star (fixedWord x) ^ 3 = 1
      rw [← star_pow, show fixedWord x ^ 3 = 1 from e, star_one]
  have sH : rowSum H = -1 := by
    rw [rowSum]
    change (∑ x, star (fixedWord x)) = _
    rw [← star_sum, show (∑ x, fixedWord x) = -1 from word_sum, star_neg, star_one]
  have same := two_time_moments 3 2 Two Nat.prime_three Nat.prime_two
    (MonoidHom.id _) Function.surjective_id place place fixedWord H
    word_letters hH word_sum sH
  have opposite := two_time_moments 3 2 Two Nat.prime_three Nat.prime_two
    (MonoidHom.id _) Function.surjective_id place place fixedWord fixedWord
    word_letters word_letters word_sum word_sum
  refine ⟨fun j => (place j).toAdd, rfl, rfl, rfl, same.1 cancel_both, opposite.2 ?_⟩
  intro s
  have inv : s⁻¹ = s := (by decide : ∀ x : Two, x⁻¹ = x) s
  change cycleCrossing (root 3) place fixedWord s +
    star (cycleCrossing (root 3) place fixedWord s⁻¹) = 0
  rw [inv, difference_word, star_sub, star_star, star_star]
  linear_combination fixed_conj s - fixed_conj (oneStep * s)

end ConductorDescent.Examples
