module

public import ConductorDescent.Support.NatOps
public import Mathlib.Data.ZMod.Basic

/-!
# Parallel arithmetic in the field of five elements

Use three bit planes to represent many scalars. The first
marks nonzero entries. The others record absolute value two
and negative sign in the centered representatives. Their values
at a zero entry are immaterial.
-/

public section

namespace ConductorDescent.DigitCheck

/-- Bits for nonzero, absolute value two, and negative sign. -/
structure Lanes where
  /-- Positions with nonzero scalar. -/
  nz : ℕ
  /-- Magnitude bit of the nonzero scalars. -/
  two : ℕ
  /-- Sign bit of the nonzero scalars. -/
  neg : ℕ

/-- Interpret one triple of bits. -/
@[expose]
def value (z t s : Bool) : ZMod 5 :=
  if z then (if s then -1 else 1) * (if t then 2 else 1) else 0

/-- Read the indicated scalar. -/
@[expose]
def Lanes.atBit (x : Lanes) (i : ℕ) : ZMod 5 :=
  value (x.nz.testBit i) (x.two.testBit i) (x.neg.testBit i)

/-- All zero entries. -/
@[expose]
def blank : Lanes := ⟨0, 0, 0⟩

/-- The indicator of a set of positions. -/
@[expose]
def mark (n : ℕ) : Lanes := ⟨n, 0, 0⟩

/-- Choose a bit from x where b is set, and from y otherwise. -/
@[expose]
def choose (b x y : ℕ) : ℕ :=
  dsimp% only [NatOps.band, NatOps.bxor]
    y ^^^ (b &&& (x ^^^ y))

/-- Choose a scalar from x where b is set, and from y otherwise. -/
@[expose]
def select (b : ℕ) (x y : Lanes) : Lanes :=
  ⟨choose b x.nz y.nz, choose b x.two y.two, choose b x.neg y.neg⟩

/-- Set the unmarked positions to zero. -/
@[expose]
def retain (b : ℕ) (x : Lanes) : Lanes :=
  dsimp% only [NatOps.band]
    ⟨b &&& x.nz, x.two, x.neg⟩

/-- Additive inverse. -/
@[expose]
def minus (x : Lanes) : Lanes :=
  dsimp% only [NatOps.bxor]
    ⟨x.nz, x.two, x.neg ^^^ x.nz⟩

/-- Multiplicative inverse, taking zero to zero. -/
@[expose]
def reciprocal (x : Lanes) : Lanes :=
  dsimp% only [NatOps.bxor]
    ⟨x.nz, x.two, x.neg ^^^ x.two⟩

/-- Multiplication, using twice two equals minus one. -/
@[expose]
def times (x y : Lanes) : Lanes :=
  dsimp% only [NatOps.band, NatOps.bxor]
    ⟨x.nz &&& y.nz, x.two ^^^ y.two, x.neg ^^^ y.neg ^^^ (x.two &&& y.two)⟩

/-- Subtract the second scalar from the first. -/
@[expose]
def diff (x y : Lanes) : Lanes :=
  dsimp% only [NatOps.band, NatOps.bxor]
    let b := x.nz &&& y.nz
    let d := x.two ^^^ y.two
    let e := x.neg ^^^ y.neg
    let ny := y.nz ^^^ y.neg
    ⟨(x.nz ^^^ y.nz) ||| (b &&& (d ||| e)),
      choose b (choose d e (x.nz ^^^ x.two)) (choose x.nz x.two y.two),
      choose b (choose (x.two &&& d) y.neg (x.neg ^^^ y.two)) (choose x.nz x.neg ny)⟩

/-- Sum of two scalars. -/
@[expose]
def plus (x y : Lanes) : Lanes := diff x (minus y)

end ConductorDescent.DigitCheck
