module

public import ConductorDescent.Interval.NineChart

/-!
# Ternary vectors encoded by two natural numbers

The first bit of a coordinate records whether the value
is nonzero. A set second bit makes the nonzero value
negative. In addition equal nonzero summands produce
their common negative, and opposite values cancel.
-/

public section

namespace ConductorDescent.Interval.Cubic

universe u v

open Nine

/-- Two masks for the nonzero entries and their signs. -/
structure Pack where
  /-- Bits set at nonzero entries. -/
  live : ℕ
  /-- Bits specifying minus signs at nonzero entries. -/
  sign : ℕ

namespace Pack

instance : DecidableEq Pack := fun p q =>
  decidable_of_iff (p.live = q.live ∧ p.sign = q.sign) (by cases p; cases q; simp)

/-- Read one coordinate as a field element. -/
@[expose]
def read (i : ℕ) (p : Pack) : F :=
  if p.live.testBit i then if p.sign.testBit i then -1 else 1 else 0

instance : Zero Pack := ⟨⟨0,0⟩⟩

instance : Neg Pack := ⟨fun p => ⟨p.live,p.live ^^^ (p.live &&& p.sign)⟩⟩

/-- Addition in all coordinates together. -/
@[expose]
def plus (p q : Pack) : Pack :=
  let one := p.live ^^^ q.live
  let both := p.live &&& q.live
  let same := both ^^^ (both &&& (p.sign ^^^ q.sign))
  let neg := (p.sign &&& p.live) ||| (q.sign &&& q.live)
  ⟨one ||| same,(one &&& neg) ||| (same ^^^ (same &&& p.sign))⟩

instance : Add Pack := ⟨plus⟩

instance : Sub Pack := ⟨fun p q => p + -q⟩

/-- Multiplication in all coordinates together. -/
@[expose]
def times (p q : Pack) : Pack :=
  let live := p.live &&& q.live
  ⟨live,live &&& (p.sign ^^^ q.sign)⟩

instance : Mul Pack := ⟨times⟩

theorem read_zero (i : ℕ) : read i 0 = 0 := by
  change read i ⟨0,0⟩ = 0
  simp [read]

theorem read_neg (i : ℕ) (p : Pack) : read i (-p) = -read i p := by
  change read i ⟨p.live,p.live ^^^ (p.live &&& p.sign)⟩ = _
  simp only [read,Nat.testBit_xor,Nat.testBit_and]
  cases p.live.testBit i <;> cases p.sign.testBit i <;> decide

theorem read_add (i : ℕ) (p q : Pack) : read i (p+q) = read i p + read i q := by
  change read i (plus p q) = _
  simp only [read,plus,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_or]
  cases p.live.testBit i <;> cases p.sign.testBit i <;>
    cases q.live.testBit i <;> cases q.sign.testBit i <;> decide

theorem read_mul (i : ℕ) (p q : Pack) : read i (p*q) = read i p * read i q := by
  change read i (times p q) = _
  simp only [read,times,Nat.testBit_xor,Nat.testBit_and]
  cases p.live.testBit i <;> cases p.sign.testBit i <;>
    cases q.live.testBit i <;> cases q.sign.testBit i <;> decide

end Pack
end ConductorDescent.Interval.Cubic
