module

public import RFW8NestedScalarGates
import Mathlib.Tactic.Ring

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace RF.Central11.W8Nested

/-- Monic polynomial coefficients, using elementary symmetric signs. -/
structure FiveCode where
  /-- First elementary symmetric coefficient of the quintic. -/
  e1 : K
  /-- Second elementary symmetric coefficient of the quintic. -/
  e2 : K
  /-- Third elementary symmetric coefficient of the quintic. -/
  e3 : K
  /-- Fourth elementary symmetric coefficient of the quintic. -/
  e4 : K
  /-- Fifth elementary symmetric coefficient of the quintic. -/
  e5 : K

/-- Coefficients of a remainder of degree at most four. -/
structure Rem5 where
  /-- Constant term of the remainder modulo the quintic. -/
  c0 : K
  /-- Linear coefficient of the remainder modulo the quintic. -/
  c1 : K
  /-- Quadratic coefficient of the remainder modulo the quintic. -/
  c2 : K
  /-- Cubic coefficient of the remainder modulo the quintic. -/
  c3 : K
  /-- Fourth-degree coefficient of the remainder modulo the quintic. -/
  c4 : K

/-- Multiply the remainder by the variable and reduce by the monic quintic. -/
@[expose] def nextRem (u : FiveCode) (r : Rem5) : Rem5 :=
  ⟨u.e5*r.c4,r.c0-u.e4*r.c4,r.c1+u.e3*r.c4,
    r.c2-u.e2*r.c4,r.c3+u.e1*r.c4⟩

/-- Coefficients of T^n modulo the actual monic quintic. -/
@[expose] def remFive (u : FiveCode) : ℕ → Rem5
  | 0 => ⟨1,0,0,0,0⟩
  | n+1 => nextRem u (remFive u n)

/-- Selected coefficient of the reduced power. -/
@[expose] def remAt (u : FiveCode) (n i : ℕ) : K :=
  match i with
  | 0 => (remFive u n).c0
  | 1 => (remFive u n).c1
  | 2 => (remFive u n).c2
  | 3 => (remFive u n).c3
  | _ => (remFive u n).c4

/-- Value of a reduced power at the specified argument. -/
@[expose] def quotientRead (u : FiveCode) (n : ℕ) (x : K) : K :=
  (remFive u n).c0+(remFive u n).c1*x+(remFive u n).c2*x^2+
    (remFive u n).c3*x^3+(remFive u n).c4*x^4

/-- Genuine monic remainder proof by multiplication and cancellation. -/
theorem quotient_read_power (u : FiveCode) (x : K)
    (hx : x^5=u.e1*x^4-u.e2*x^3+u.e3*x^2-u.e4*x+u.e5) (n : ℕ) :
    quotientRead u n x = x^n := by
  induction n with
  | zero => simp [quotientRead,remFive]
  | succ n ih =>
    calc
      _ = x*quotientRead u n x := by
        simp only [quotientRead,remFive,nextRem]
        calc
          _ = (remFive u n).c4*
                (u.e1*x^4-u.e2*x^3+u.e3*x^2-u.e4*x+u.e5) +
                x*((remFive u n).c0+(remFive u n).c1*x+
                  (remFive u n).c2*x^2+(remFive u n).c3*x^3) := by ring
          _ = _ := by rw [← hx]; ring
      _ = _ := by rw [ih,pow_succ]; ring

/-- Product of matching remainder coefficients for the two quintics. -/
@[expose] def oneTerm (u v : FiveCode) (k i : ℕ) : K :=
  remAt u k i * remAt v k i

/-- Two-row minor of the remainder coefficient table. -/
@[expose] def twoMinor (u : FiveCode) (i j k l : ℕ) : K :=
  remAt u k i*remAt u l j-remAt u l i*remAt u k j

/-- Product of corresponding two-row minors of the two tables. -/
@[expose] def twoTerm (u v : FiveCode) (i j k l : ℕ) : K :=
  twoMinor u i j k l * twoMinor v i j k l

/-- Exact normalized exponent groups from five distinct exponents
of total 10+r. At r≤6 at most two exponent columns can be ≥5.
The low standard-basis columns therefore leave only one coordinate
or one 2-by-2 minor. Expansion signs cancel between the two sides.
The literal coefficients are the ratios product(i!)/product(k_i!). -/
@[expose] def H (u v : FiveCode) (r : ℕ) : K :=
  match r with
  | 0 => 1
  | 1 => 9*oneTerm u v 5 4
  | 2 => 7*oneTerm u v 6 4+5*oneTerm u v 5 3
  | 3 => oneTerm u v 7 4+10*oneTerm u v 6 3+9*oneTerm u v 5 2
  | 4 => 7*oneTerm u v 8 4+3*oneTerm u v 7 3+
      2*twoTerm u v 3 4 5 6+7*oneTerm u v 6 2+10*oneTerm u v 5 1
  | 5 => 2*oneTerm u v 9 4+10*oneTerm u v 8 3+
      5*twoTerm u v 3 4 5 7+oneTerm u v 7 2+
      8*twoTerm u v 2 4 5 6+9*oneTerm u v 6 1+10*oneTerm u v 5 0
  | 6 => 9*oneTerm u v 10 4+6*oneTerm u v 9 3+
      2*twoTerm u v 3 4 5 8+10*twoTerm u v 3 4 6 7+
      7*oneTerm u v 8 2+9*twoTerm u v 2 4 5 7+
      2*twoTerm u v 2 3 5 6+6*oneTerm u v 7 1+
      4*twoTerm u v 1 4 5 6+9*oneTerm u v 6 0
  | _ => 0

/-- The column quintic obtained by appending the genuine exclusive key
v to the omitted quartic; d3 has been eliminated by the leading jet. -/
@[expose] def appended (t x z h v : K) : FiveCode :=
  let d3 := -h*(1+x+z)-t
  ⟨t+v,x+v*t,d3+v*x,z+v*d3,v*z⟩

/-- Actual normalized sine-factor coefficients. Factorials 3!,5!,7!
have residues inverses 2,10,6 respectively modulo eleven. -/
@[expose] def T (u : FiveCode) (t x z h v : K) (r : ℕ) : K :=
  let C := appended t x z h v
  let b := v-h
  H u C r +
    (if 2≤r then 2*b^2*H u C (r-2) else 0) +
    (if 4≤r then 10*b^4*H u C (r-4) else 0) +
    (if 6≤r then 6*b^6*H u C (r-6) else 0)

/-- Difference of the relative contributions at one and minus one. -/
@[expose] def relativeDiff (u : FiveCode) (t x z h : K) (r : ℕ) : K :=
  T u t x z h 1 r-T u t x z h (-1) r

end RF.Central11.W8Nested
