module

public import ConductorDescent.Interval.FifteenColours
public import ConductorDescent.Interval.FifteenScores

/-!
# Balancing the lift statistics

The two corrected lags of either ternary representative have six
positions of each colour. The grid identity forces the same number
of each colour even after fixing a fifth-root difference. Thus each
difference contributes a fixed amount per triple, for every scaling.
-/

public section

namespace ConductorDescent.Interval.Fifteen

variable {I : Type} [Fintype I]

private theorem sum_joint (W : I → Fin 3) (U : I → Fin 5)
    (f : Fin 3 → Fin 5 → ℕ) :
    ∑ x, f (W x) (U x) = ∑ b, ∑ a, joint W U a b * f a b := by
  simp only [joint, Finset.card_filter, Finset.sum_mul, ite_mul, one_mul, zero_mul]
  conv_rhs =>
    enter [2, b]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 5)))]
  simp [ite_and]

private theorem sum_label (W : I → Fin 3) (U : I → Fin 5) :
    ∑ b, joint W U 0 b = Eight.counts W 0 := by
  simp only [joint, Eight.counts, Finset.card_filter, ite_and]
  rw [Finset.sum_comm]
  simp

private theorem balanced (W : I → Fin 3) (U : I → Fin 5) (n : Eight.counts W 0 = 6)
    (eq : ∀ a b, joint W U a b = joint W U 0 b) (large : Bool) (t : Fin 8) (m : Fin 5) :
    ∑ x, term large t (W x) (U x * m) = 54 * modulus large := by
  rw [sum_joint W U (fun a b => term large t a (b * m))]
  simp only [Fin.sum_univ_three, eq 1, eq 2, ← Nat.left_distrib,
    term_sum, ← Finset.sum_mul, sum_label, n]
  omega

private theorem six : ∀ (s v : Fin 3), (s = 0 ∧ v = 1) ∨ (s = 2 ∧ v = 2) →
    ∀ t : Fin 8, t = 1 ∨ t = 2 → ∀ a,
      Eight.counts (Eight.corrected (pattern s) (pattern v) (Multiplicative.ofAdd t)) a = 6 := by
  decide +kernel

private theorem contribution (W : Ternary.Word) (U : Labels) (large : Bool)
    (t : Fin 8) (m : Fin 5) :
    (∑ x, term large t (Eight.completed (fun i => W i - W (i + t)) x)
      (Eight.completed (fun i => U i - U (i + t)) x * m)) =
    3 * modulus large + lagScore large t W (scale m U) := by
  rw [Fintype.sum_option, sum_positions]
  change term large t 0 (0 * m) + (∑ i, term large t (W i - W (i + t))
    ((U i - U (i + t)) * m)) = _
  simp only [zero_mul, correction, lagScore, scale, sub_mul]

private theorem lag (large : Bool) {ξ : ℂ} (h : IsPrimitiveRoot ξ 15) {s v : Fin 3}
    (words : (s = 0 ∧ v = 1) ∨ (s = 2 ∧ v = 2)) {U Z : Labels}
    (pair : (decode ξ (pattern s) U, decode ξ (pattern v) Z) ∈ legendrePairs 15 (CyclicTime 8))
    (m : Fin 5) (t : Fin 8) (ht : t = 1 ∨ t = 2) :
    lagScore large t (pattern s) (scale m U) + lagScore large t (pattern v) (scale m Z) =
      48 * modulus large := by
  have ne : (Multiplicative.ofAdd t : CyclicTime 8) ≠ 1 :=
    (show t ≠ 0 by omega)
  have g := lag_grid h pair ne
  have count := six s v words t ht
  simp only [count] at g
  have eq := balanced _ (Eight.corrected U Z (Multiplicative.ofAdd t)) (count 0)
    (fun a b => by have x := g a b; have y := g 0 b; omega) large t m
  rw [Fintype.sum_sum_type] at eq
  have total := congrArg₂ (· + ·) (contribution (pattern s) U large t m)
    (contribution (pattern v) Z large t m)
  have := total.symm.trans eq
  omega

/-- Necessary equalities for the two-lag test, for every scaling of the labels. -/
theorem score_total (large : Bool) {ξ : ℂ} (h : IsPrimitiveRoot ξ 15) {s v : Fin 3}
    (words : (s = 0 ∧ v = 1) ∨ (s = 2 ∧ v = 2)) {U Z : Labels}
    (pair : (decode ξ (pattern s) U, decode ξ (pattern v) Z) ∈ legendrePairs 15 (CyclicTime 8))
    (m : Fin 5) :
    score large s (scale m U) + score large v (scale m Z) = 96 * modulus large := by
  have l := lag large h words pair m 1 (.inl rfl)
  have r := lag large h words pair m 2 (.inr rfl)
  unfold score
  omega

end ConductorDescent.Interval.Fifteen
