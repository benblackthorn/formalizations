module

public import ConductorDescent.SmallNorm.EightCodes
public import ConductorDescent.SmallNorm.HalfTest

/-!
# Comparing the two halves at eight

Test the complement of the second score against the mask for the
first. The extra summand accounts for the two corrections at each
of the four lags outside the subgroup.
-/

public section

namespace ConductorDescent.SmallNorm.Eight

/-- A second row must have a complementary first score. -/
@[expose]
def partner (a : ℕ) : Bool :=
  mask.testBit ((32749 - (a + 8 * weight 0) % 32749) % 32749)

private theorem five : ∀ a b c d e f g, count (colors a b c d e f g) = 4 →
    ∀ t : Fin (21 + 1), partner (score (freeFive (offset t)) (colors a b c d e f g)) =
      false := by
  intro a b
  cases a <;> cases b <;> decide +kernel

private theorem three : ∀ a b c d e f g, count (colors a b c d e f g) = 4 →
    ∀ t : Fin (35 + 1), partner (score (freeThree (offset t)) (colors a b c d e f g)) =
      false := by
  intro a b c
  cases a <;> cases b <;> cases c <;> decide +kernel

private theorem fixed : ∀ a b c d e f g, count (colors a b c d e f g) = 4 →
    partner (score fourPairs (colors a b c d e f g)) = false ∧
    partner (score long (colors a b c d e f g)) = false ∧
    ∀ i, partner (score (mixed i) (colors a b c d e f g)) = false := by
  decide +kernel

private theorem normalize {s : Fin 8 → Bool} (half : Halves 4 s) :
    ∃ a b c d e f g, count (colors a b c d e f g) = 4 ∧
      ∀ W, score W s = score W (colors a b c d e f g) := by
  let t := fun i => s i == s 0
  have eq : colors (t 1) (t 2) (t 3) (t 4) (t 5) (t 6) (t 7) = t := by
    funext i
    fin_cases i <;> simp [colors, t]
  refine ⟨t 1, t 2, t 3, t 4, t 5, t 6, t 7, ?_, ?_⟩
  · rw [eq]
    rw [count]
    cases h : s 0
    · have point (i) : (if t i then 1 else 0) = if s i then 0 else 1 := by
        unfold t
        rw [h]
        cases s i <;> decide
      simp only [point]
      exact half.2
    simpa [t, h] using half.1
  intro W
  have same (i j) : t i = t j ↔ s i = s j := by
    unfold t
    cases s i <;> cases s j <;> cases s 0 <;> decide
  rw [eq]
  simp only [score, same]

/-- The possible companion codes. -/
@[expose]
def Second (Y : Code) : Prop :=
  (∃ t : Fin (21 + 1), Y = freeFive (offset t)) ∨
  (∃ t : Fin (35 + 1), Y = freeThree (offset t)) ∨
  Y = fourPairs ∨ Y = long ∨ ∃ i, Y = mixed i

theorem first_mask {s : Fin 8 → Bool} (half : Halves 4 s) (t : Fin (21 + 1)) :
    mask.testBit (score (first (offset t)) s % 32749) = true := by
  obtain ⟨a, b, c, d, e, f, g, hc, eq⟩ := normalize half
  rw [eq]
  exact first_checked _ _ _ _ _ _ _ hc t

theorem second_mask {s : Fin 8 → Bool} (half : Halves 4 s) {W : Code} (second : Second W) :
    partner (score W s) = false := by
  obtain ⟨a, b, c, d, e, f, g, hc, eq⟩ := normalize half
  rw [eq]
  rcases second with ⟨t, rfl⟩ | ⟨t, rfl⟩ | rfl | rfl | ⟨i, rfl⟩
  · exact five _ _ _ _ _ _ _ hc t
  · exact three _ _ _ _ _ _ _ hc t
  · exact (fixed _ _ _ _ _ _ _ hc).1
  · exact (fixed _ _ _ _ _ _ _ hc).2.1
  exact (fixed _ _ _ _ _ _ _ hc).2.2 i

end ConductorDescent.SmallNorm.Eight
