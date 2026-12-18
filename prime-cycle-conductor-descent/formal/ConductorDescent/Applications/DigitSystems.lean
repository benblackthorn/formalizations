module

public import ConductorDescent.Applications.DigitPositions
public import ConductorDescent.Applications.MotionBinaryRoster
public import ConductorDescent.Applications.MotionLists

/-!
# The 2616 digit systems

Number the two relative signs and four orientation choices by
three bits. The two projected equations and the 32 list tests
are now specified for each system. Collapse means that they
force both digit words to be zero.
-/

public section

namespace ConductorDescent.DigitCheck

open Motion

/-- Physical support of the first moving row. -/
@[expose]
def leftMask (n : ℕ) : Finset (ZMod 29) := Finset.univ.filter fun i => xBit n i.val

/-- Physical support of the second moving row. -/
@[expose]
def rightMask (n : ℕ) : Finset (ZMod 29) := Finset.univ.filter fun i => yBit n i.val

/-- Highest of the three bits. -/
@[expose]
def relative (c : ℕ) : ℤ := if c.testBit 2 then -1 else 1

/-- One of the two low bits, indexed by the projector. -/
@[expose]
def direction (c : ℕ) (p : Bool) : Bool := c.testBit p.toNat

/-- A solution of one specified homogeneous system. -/
structure Solution (n c : ℕ) (u v : ResidueWord) : Prop where
  pivot : u (Multiplicative.ofAdd (anchor n)) = 0
  linear : ListTests (signed (leftMask n) 1) (signed (rightMask n) (relative c)) u v 1
  quadratic : ListTests (signed (leftMask n) 1) (signed (rightMask n) (relative c)) u v 2
  projections : ∀ p, convolution (projector p)
    (discrepancy (signed (leftMask n) 1) (signed (rightMask n) (relative c)) u v
      (direction c p)) = 0

/-- The homogeneous system admits only the zero solution. -/
@[expose]
def Collapse (n c : ℕ) : Prop := ∀ u v, Solution n c u v → u = 0 ∧ v = 0

theorem physical {n : ℕ} (hn : n < 327) :
    leftMask n = OddCatalog.first (address n) ∧ rightMask n = OddCatalog.second (address n) := by
  constructor
  · ext i
    have he := first_bit hn i.val_lt
    rw [ZMod.natCast_zmod_val] at he
    simp only [leftMask, Finset.mem_filter, Finset.mem_univ, true_and, he]
  ext i
  have he := second_bit hn i.val_lt
  rw [ZMod.natCast_zmod_val] at he
  simp only [rightMask, Finset.mem_filter, Finset.mem_univ, true_and, he]

end ConductorDescent.DigitCheck
