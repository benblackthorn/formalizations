module

public import BHP6DitaBoard

import Mathlib.Tactic.NoncommRing

public section

noncomputable section

namespace BHP6.Dita
open Complex
open scoped BigOperators ComplexConjugate

theorem left_gram {c : ℂ} (hc : c * conj c = 1) : back c * W c = 6 := by
  unfold W back
  calc
    _ = 1 - J c * J c := by noncomm_ring
    _ = 6 := by rw [skew_square hc, sub_neg_eq_add]; norm_num

theorem right_gram {c : ℂ} (hc : c * conj c = 1) : W c * back c = 6 := by
  unfold W back
  calc
    _ = 1 - J c * J c := by noncomm_ring
    _ = 6 := by rw [skew_square hc, sub_neg_eq_add]; norm_num

theorem off_gram {c : ℂ} (hc : c * conj c = 1) (i j : Site) (ne : i ≠ j) :
    (∑ k, W c i k * conj (W c j k)) = 0 := by
  simp_rw [reverse]
  have sixId : (6 : Mat) = 1+1+1+1+1+1 := by norm_num
  rw [← Matrix.mul_apply, right_gram hc, sixId]
  simp [ne]

theorem twice_cancel (X : Mat) (e : 2*X = 0) : X = 0 := by
  rw [two_mul] at e
  apply Matrix.ext
  intro i j
  have cell : X i j + X i j = 0 := congrArg (fun M : Mat => M i j) e
  change X i j = 0
  linear_combination (1/2 : ℂ) * cell

theorem six_cancel (X : Mat) (e : 6*X = 0) : X = 0 := by
  have expand : 6*X = X+X+X+X+X+X := by noncomm_ring
  rw [expand] at e
  apply Matrix.ext
  intro i j
  have cell : X i j + X i j + X i j + X i j + X i j + X i j = 0 :=
    congrArg (fun M : Mat => M i j) e
  change X i j = 0
  linear_combination (1/6 : ℂ) * cell

/-- Two products arising from the differentiated shifted-matrix identity. -/
@[expose] def leftSide (c : ℂ) (P A : Mat) : Mat := (P+A) * back c + W c * (P-A)
/-- Sum of the symmetric term and the anticommutator with the skew term. -/
@[expose] def rightSide (c : ℂ) (P A : Mat) : Mat := 2*P + (J c*A + A*J c)

theorem operator {c : ℂ} (hc : c * conj c = 1) (P A : Mat) :
    leftSide c P A = 0 ↔ rightSide c P A = 0 := by
  constructor
  · intro e
    have mirror : back c * (P+A) + (P-A) * W c = 0 := by
      apply six_cancel
      calc
        _ = back c * (P+A) * (back c * W c) +
            (back c * W c) * (P-A) * W c := by
              rw [left_gram hc]
              noncomm_ring
        _ = back c * leftSide c P A * W c := by unfold leftSide; noncomm_ring
        _ = 0 := by rw [e, mul_zero, zero_mul]
    apply twice_cancel
    calc
      _ = -(leftSide c P A + (back c * (P+A) + (P-A) * W c)) := by
        unfold leftSide rightSide back W
        noncomm_ring
      _ = 0 := by rw [e, mirror, add_zero, neg_zero]
  · intro e
    have comm : J c * P - P * J c = 0 := by
      apply twice_cancel
      calc
        _ = J c * rightSide c P A - rightSide c P A * J c -
            (J c * J c * A - A * (J c * J c)) := by unfold rightSide; noncomm_ring
        _ = 0 := by rw [e, skew_square hc]; noncomm_ring
    calc
      _ = J c * P - P * J c - rightSide c P A := by
        unfold leftSide rightSide back W
        noncomm_ring
      _ = 0 := by rw [comm, e, sub_zero]

end BHP6.Dita
