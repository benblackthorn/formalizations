module

public import ConductorDescent.Applications.DigitLines

/-!
# One complete batch of digit systems

A successful verification uses a sufficiently long coordinate
parametrization. The leading products force every nonzero
point into the projective enumeration.
-/

public section

namespace ConductorDescent.DigitCheck

open Motion

/-- Check the coordinate count, the leading products and every normalized tail. -/
@[expose]
def verify (B : Batch) (k e m t : ℕ) : Bool :=
  let d := k + e
  let Q := quadratics B d (coordinates B d)
  dimension B d == mask B.width &&
    locked B.width d k Q == mask B.width &&
    allLines B.width k e m t Q

variable {B : Batch} {p k e m t : ℕ}

theorem collapse_of_verified (hp : p < B.width) (hn : B.row p < 327)
    (hm : triangle k + m ≤ triangle (k + e)) (h : verify B k e m t = true) :
    Collapse (B.row p) (B.code p) := by
  simp only [verify, Bool.and_eq_true, beq_iff_eq] at h
  apply Spans.collapse (coordinates_span hp hn (d := k + e) (by rw [h.1.1, mask_bit hp])) hp
  exact (no_tail hp hm h.2).no_point hp (by rw [h.1.2, mask_bit hp])

end ConductorDescent.DigitCheck
