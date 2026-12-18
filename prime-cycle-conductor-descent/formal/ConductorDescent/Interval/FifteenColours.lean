module

public import ConductorDescent.Interval.FifteenGrid
import ConductorDescent.Interval.PrimeInventory

/-!
# The ternary counts of a normalized fifteenth-root pair

In a completed row each colour count is three modulo five, so the
three counts must all equal three. The two corrections force at least
six zero differences in a corrected lag. Counting coincidences over
all lags shows equality at each one.
-/

public section

namespace ConductorDescent.Interval.Fifteen

open Ternary

variable {ξ : ℂ} {W V : Word} {U Z : Labels}

theorem count_total {I : Type} [Fintype I] (X : I → Fin 3) :
    Eight.counts X 0 + Eight.counts X 1 + Eight.counts X 2 = Fintype.card I := by
  simp only [Eight.counts, Finset.card_filter, ← Finset.sum_add_distrib]
  have each (j : Fin 3) :
      ((if j = 0 then 1 else 0) + (if j = 1 then 1 else 0) + (if j = 2 then 1 else 0) : ℕ) = 1 :=
    by fin_cases j <;> decide
  simp only [each, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]

/-- Each ternary colour has exactly the same three fifth-root labels
in the completed row. -/
theorem row_counts (h : IsPrimitiveRoot ξ 15) (sum : rowSum (decode ξ W U) = -1) :
    (∀ a, Eight.counts (Eight.completed W) a = 3) ∧
    (∀ a b, joint (Eight.completed W) (Eight.completed U) a b =
      joint (Eight.completed W) (Eight.completed U) 0 b) := by
  have letters : IsRow 15 (decode ξ W U) := fun _ => letter_root h _ _
  have van := (completed_zero letters sum).2
  rw [funext (decode_completed ξ W U)] at van
  have g := grid h (Eight.completed W) (Eight.completed U) van
  have total := count_total (Eight.completed W)
  rw [Fintype.card_option, Fintype.card_multiplicative, ZMod.card] at total
  simp only [Fintype.card_option, Fintype.card_multiplicative, ZMod.card] at g
  have low (a : Fin 3) : 3 ≤ Eight.counts (Eight.completed W) a := by
    have := g a 0
    omega
  have each (a : Fin 3) : Eight.counts (Eight.completed W) a = 3 := by
    have l := low 0
    have m := low 1
    have r := low 2
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl <;> omega
  refine ⟨each, fun a b => ?_⟩
  have x := g a b
  have y := g 0 b
  rw [each] at x y
  omega

theorem sum_positions (f : CyclicTime 8 → ℕ) :
    ∑ x, f x = ∑ i : Fin 8, f (Multiplicative.ofAdd i) :=
  (Equiv.sum_comp (Multiplicative.ofAdd : Fin 8 ≃ CyclicTime 8) f).symm

private theorem count_at (W : Word) (i : Fin 3) :
    Eight.counts (Eight.completed W) i = (if i = 0 then 1 else 0) + count W i := by
  rw [Eight.counts, Finset.card_filter, Fintype.sum_option, sum_positions]
  simp only [eq_comm (a := i) (b := 0)]
  rfl

theorem ternary_counts (h : IsPrimitiveRoot ξ 15) (sum : rowSum (decode ξ W U) = -1)
    (a : Fin 3) : count W a = (if a = 0 then 2 else 3) := by
  have eq := (row_counts h sum).1 a
  rw [count_at] at eq
  split at eq <;> simp_all
  omega

/-- The same grid identity applied to a pooled lag, including its corrections. -/
theorem lag_grid (h : IsPrimitiveRoot ξ 15)
    (pair : (decode ξ W U, decode ξ V Z) ∈ legendrePairs 15 (CyclicTime 8))
    {t : CyclicTime 8} (ne : t ≠ 1) (a : Fin 3) (b : Fin 5) :
    15 * joint (Eight.corrected W V t) (Eight.corrected U Z t) a b + 18 =
      3 * Eight.counts (Eight.corrected W V t) a +
      5 * Eight.counts (Eight.corrected U Z t) b := by
  have van := corrected_zero pair ne
  rw [funext (decode_corrected h W V U Z t)] at van
  have g := grid h (Eight.corrected W V t) (Eight.corrected U Z t) van a b
  rwa [Fintype.card_sum, Fintype.card_option, Fintype.card_multiplicative, ZMod.card] at g

private theorem lag_zero (W V : Word) (t : Fin 8) :
    Eight.counts (Eight.corrected W V (Multiplicative.ofAdd t)) 0 =
      2 + same W t + same V t := by
  have each (A : Word) :
      Eight.counts (Eight.completed (fun x => A x - A (x + t))) 0 = 1 + same A t := by
    rw [count_at]
    simp [count, same, sub_eq_zero]
  rw [Eight.counts, Finset.card_filter, Fintype.sum_sum_type]
  unfold Eight.counts at each
  simp only [Finset.card_filter] at each
  exact (congrArg₂ (· + ·) (each W) (each V)).trans (by omega)

private theorem coincidence_total (h : IsPrimitiveRoot ξ 15) (sum : rowSum (decode ξ W U) = -1) :
    ∑ t, same W t = 22 := by
  unfold same
  rw [Finset.sum_comm]
  have fixed (x : Fin 8) : (∑ t, if W x = W (x + t) then 1 else 0) =
      (3 - if W x = 0 then 1 else 0 : ℕ) := by
    have eq : (∑ t, if W x = W (x + t) then 1 else 0) = count W (W x) := by
      simp only [count, eq_comm (a := W x)]
      exact Equiv.sum_comp (Equiv.addLeft x) (fun t => if W t = W x then 1 else (0 : ℕ))
    rw [eq, ternary_counts h sum]
    split <;> decide
  have two : count W 0 = 2 := ternary_counts h sum 0
  have split (x : Fin 8) : (∑ t, if W x = W (x + t) then 1 else 0) +
      (if W x = 0 then 1 else 0) = 3 := by rw [fixed]; split <;> decide
  have eq := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => split x)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, show (∑ x, if W x = 0 then 1 else 0) = 2 from two] at eq
  omega

/-- Every nonidentity lag gives exactly four coincidences in the
two projected rows, before adding the two corrections. -/
theorem coincidences (h : IsPrimitiveRoot ξ 15)
    (pair : (decode ξ W U, decode ξ V Z) ∈ normalizedPairs 15 (CyclicTime 8))
    (t : Fin 8) (ne : t ≠ 0) : same W t + same V t = 4 := by
  let f : Fin 8 → ℕ := fun i => if i = 0 then 16 else 4
  have low (i : Fin 8) : f i ≤ same W i + same V i := by
    by_cases hi : i = 0
    · simp [f, hi, same]
    · have g := lag_grid h pair.1 (t := Multiplicative.ofAdd i) hi 0 0
      rw [lag_zero] at g
      simp only [f, ite_eq_right hi]
      omega
  have total : (∑ i, f i) = ∑ i, (same W i + same V i) := by
    rw [Finset.sum_add_distrib, coincidence_total h pair.2.1, coincidence_total h pair.2.2]
    decide
  have eq := (Finset.sum_eq_sum_iff_of_le (fun i _ => low i)).mp total t (Finset.mem_univ _)
  simpa [f, ne] using eq.symm

end ConductorDescent.Interval.Fifteen
