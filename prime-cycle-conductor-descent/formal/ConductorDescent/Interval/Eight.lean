module

public import ConductorDescent.Statements.EightRows
import ConductorDescent.Interval.Counting
import ConductorDescent.Interval.MixedPair
import ConductorDescent.Interval.Primary
import ConductorDescent.Interval.TernaryClasses
import ConductorDescent.Boundary.Roots

/-!
# Three representatives and the projection on fifteenth roots

The primary projection on any odd multiple of fifteen restricts to the tenth
power on the fifteenth roots. In particular this formula still holds when
the larger alphabet contains ninth roots.
-/

public section

namespace ConductorDescent

open Boundary

namespace Interval.Eight

/-- Decompose a fifteenth root into its cube-root and fifth-root parts. -/
theorem project_fifteen {k : ℕ} (hk : 0 < k) (dvd : 15 ∣ k) {z : ℂ} (hz : z ∈ roots 15) :
    primaryProjection k 3 z = z ^ 10 := by
  have three : 3 ∣ k := (show 3 ∣ 15 by decide).trans dvd
  have five : 5 ∣ k := (show 5 ∣ 15 by decide).trans dvd
  obtain ⟨_, _, parts, _, _, mul, _, kill, fix, _, _⟩ :=
    projection_preserves_cycles.{0} k 3 hk (by decide) three
  have mid : 5 ∣ k / 3 ^ k.factorization 3 := by
    have h := parts ▸ five
    exact ((Nat.prime_five.dvd_mul).mp h).resolve_left fun bad =>
      (by decide : ¬5 ∣ 3) (Nat.prime_five.dvd_of_dvd_pow bad)
  have cube : z ^ 10 ∈ roots 3 := by
    change (z ^ 10) ^ 3 = 1
    rw [← pow_mul, show 10 * 3 = 15 * 2 from rfl, pow_mul, hz, one_pow]
  have fifth : z ^ 6 ∈ roots 5 := by
    change (z ^ 6) ^ 5 = 1
    rw [← pow_mul, show 6 * 5 = 15 * 2 from rfl, pow_mul, hz, one_pow]
  have split : z ^ 10 * z ^ 6 = z := by
    rw [← pow_add, show 10 + 6 = 15 + 1 from rfl, pow_succ, hz, one_mul]
  calc
    _ = primaryProjection k 3 (z ^ 10 * z ^ 6) := congrArg _ split.symm
    _ = _ := by
      rw [mul _ (letter_of_dvd three cube) _ (letter_of_dvd five fifth), fix _ cube,
        kill _ (letter_of_dvd mid fifth), mul_one]

private theorem tercode (ξ : ℂ) (U : Fin 8 → ℕ) (W : Ternary.Word)
    (e : ∀ i, U i = 5 * (W i).val) : eightRow ξ U = Ternary.row (ξ ^ 5) W := by
  funext x
  exact (congrArg (ξ ^ ·) (e x.toAdd)).trans (pow_mul ξ 5 _)

end Interval.Eight

open ConductorDescent.Interval

/-- The three representatives after the exceptional lifts theorem. In each completed
row of the third pair, each occupied residue modulo five occurs at all three lifts.
At each nonidentity lag the corrected list has one copy of every fifteenth root
and one extra copy of every third root. -/
theorem order_eight_examples :
  ∀ ξ : ℂ, IsPrimitiveRoot ξ 15 →
    let A := eightRow ξ ![0, 5, 5, 5, 0, 10, 10, 10]
    let B := eightRow ξ ![0, 5, 10, 5, 0, 10, 5, 10]
    let C := eightRow ξ ![0, 5, 5, 10, 0, 10, 10, 5]
    let D := eightRow ξ ![1, 5, 11, 6, 14, 10, 4, 9]
    let E := eightRow ξ ![2, 3, 8, 10, 13, 12, 7, 5]
    (∃ X Y : Set (CyclicPair 8), TernaryClassesAtEight X Y ∧ (A, B) ∈ X ∧ (C, C) ∈ Y) ∧
    (∀ k : ℕ, 15 ∣ k → Odd k →
      (D, E) ∈ normalizedPairs k (CyclicTime 8) \ normalizedPairs 3 (CyclicTime 8) ∧
      ∀ j : ℕ, primaryProjection k 3 (ξ ^ j) = ξ ^ ((10 * j) % 15)) ∧
    (∀ j : Fin 15,
      occurrences (completedRow D) (ξ ^ j.val) = (if j.val % 5 ∈ [0, 1, 4] then 1 else 0) ∧
      occurrences (completedRow E) (ξ ^ j.val) = (if j.val % 5 ∈ [0, 2, 3] then 1 else 0)) ∧
    ∀ t : CyclicTime 8, t ≠ 1 → ∀ j : Fin 15,
      occurrences (correctedList D E t) (ξ ^ j.val) = (if j.val % 5 = 0 then 2 else 1) := by
  intro ξ h A B C D E
  have ht : IsPrimitiveRoot (ξ ^ 5) 3 := h.pow (by decide) rfl
  refine ⟨?_, ?_, Eight.mixed_rows h, Eight.mixed_lags h⟩
  · have a : A = Ternary.row (ξ ^ 5) Ternary.first :=
      Eight.tercode ξ _ _ (by decide)
    have b : B = Ternary.row (ξ ^ 5) Ternary.second :=
      Eight.tercode ξ _ _ (by decide)
    have c : C = Ternary.row (ξ ^ 5) Ternary.repeated :=
      Eight.tercode ξ _ _ (by decide)
    rw [a, b, c]
    exact ⟨_, _, Ternary.class_table ht⟩
  · intro k dvd odd
    have pair := Eight.mixed_pair h
    refine ⟨⟨normalized_mono dvd pair.1, pair.2⟩, fun j => ?_⟩
    rw [Eight.project_fifteen odd.pos dvd (letter_pow h.pow_eq_one), ← pow_mul, mul_comm j 10,
      h.eq_orderOf, pow_mod_orderOf]

end ConductorDescent
