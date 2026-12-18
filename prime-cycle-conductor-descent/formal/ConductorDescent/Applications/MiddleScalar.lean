module

public import Mathlib.Algebra.Field.Defs
import Mathlib.Tactic.LinearCombination

/-!
# Eliminating the two extreme entries

At the two reciprocal frequencies, x and x' are the transforms
of one parity class. The entries p and q lie in the middle
levels, with p in the class of x. Thus the two remaining
entries are x−p and −x−q. Interchanging classes replaces x
by −x.
-/

public section

namespace ConductorDescent.MiddleMasks

variable {K : Type*} [Field K]

/-- A vanishing skew product and a relation on the two endpoint norms. -/
structure Balance (x x' p p' q q' : K) : Prop where
  skew : p * q' = q * p'
  norms : ((x - p) * (x' - p') - x * x') * ((x + q) * (x' + q') - x * x') +
    x * x' * q * p' = 0

/-- The parity relation and both directions of the two largest displacements. -/
structure Steps (x x' p p' q q' y y' r r' s s' : K) : Prop where
  parity : x * x' + y * y' = 0
  top : (x - p) * (-x' - q') + (y - r) * (-y' - s') = 0
  base : (x' - p') * (-x - q) + (y' - r') * (-y - s) = 0
  up : q * (-x' - q') + (x - p) * p' + (s * (-y' - s') + (y - r) * r') = 0
  down : q' * (-x - q) + (x' - p') * p + (s' * (-y - s) + (y' - r') * r) = 0

variable {x x' p p' q q' y y' r r' s s' : K}

theorem Balance.flip (h : Balance x x' p p' q q') : Balance (-x) (-x') q q' p p' := by
  refine ⟨h.skew.symm, ?_⟩
  linear_combination h.norms + x * x' * h.skew

theorem Steps.flip (h : Steps x x' p p' q q' y y' r r' s s') :
    Steps (-x) (-x') q q' p p' (-y) (-y') s s' r r' := by
  constructor
  · linear_combination h.parity
  · linear_combination h.base
  · linear_combination h.top
  · linear_combination h.down
  · linear_combination h.up

private theorem reduced (h : Steps x x' p p' q q' y y' r r' 0 0) :
    Balance x x' p p' q q' := by
  have hd : (y - r) * (y' - r') =
      x * x' - (x + q) * (x' + q') - (x - p) * (x' - p') + q * p' := by
    linear_combination -h.base - h.down
  have he : (x - p) * (x' - p') * ((x + q) * (x' + q')) +
      x * x' * ((y - r) * (y' - r')) = 0 := by
    linear_combination ((x' - p') * (-x - q)) * h.top + ((y - r) * y') * h.base +
      ((y - r) * (y' - r')) * h.parity
  constructor
  · linear_combination hd + h.top + h.up
  linear_combination he - (x * x') * hd

theorem Steps.balance (h : Steps x x' p p' q q' y y' r r' s s')
    (he : (r = 0 ∧ r' = 0) ∨ (s = 0 ∧ s' = 0)) : Balance x x' p p' q q' := by
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simpa only [neg_neg] using (reduced h.flip).flip
  exact reduced h

theorem Balance.linear (h : Balance x x' p p' q q') (hq : q ≠ 0) :
    let t := p * x' + x * p'
    let c := p * p' - t
    c * p' * q + (c * t + x * x' * (p * p')) = 0 := by
  dsimp only
  apply mul_left_cancel₀ hq
  linear_combination p * h.norms - ((p * p' - (p * x' + x * p')) * (q + x)) * h.skew

end ConductorDescent.MiddleMasks
