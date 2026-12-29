module

public import Cyc22EraseLiveThreeBelow

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

/- Move the residual phase without dividing by a sum, a moment, or a
   vanishing characteristic-zero coordinate. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Moment
open scoped BigOperators Classical
open First (Packet shift)
variable {a : Packet}

theorem tail8 (lo : Below a) (z : m 7 a = 0) (d : Axis) :
    m 8 (shift d a) = m 8 a + 28*d^2*m 6 a := by
  have f : (fun x : Axis => (x+d)^8) = fun x : Axis =>
      d^8*x^0 + (8*d^7)*x^1 + (28*d^6)*x^2 + (56*d^5)*x^3 + (70*d^4)*x^4 +
      (56*d^3)*x^5 + (28*d^2)*x^6 + (8*d)*x^7 + 1*x^8 := by funext x; ring
  rw [slid,f]
  simp only [channel_add,channel_term,lo.m0,lo.m1,lo.m2,lo.m3,lo.m4,lo.m5,z]
  ring

theorem tail9 (lo : Below a) (z : m 7 a = 0) (d : Axis) :
    m 9 (shift d a) = m 9 a + 9*d*m 8 a + 84*d^3*m 6 a := by
  have f : (fun x : Axis => (x+d)^9) = fun x : Axis =>
      d^9*x^0 + (9*d^8)*x^1 + (36*d^7)*x^2 + (84*d^6)*x^3 + (126*d^5)*x^4 +
      (126*d^4)*x^5 + (84*d^3)*x^6 + (36*d^2)*x^7 + (9*d)*x^8 + 1*x^9 := by
    funext x; ring
  rw [slid,f]
  simp only [channel_add,channel_term,lo.m0,lo.m1,lo.m2,lo.m3,lo.m4,lo.m5,z]
  ring

theorem tail10 (lo : Below a) (z : m 7 a = 0) (d : Axis) :
    m 10 (shift d a) = m 10 a + 10*d*m 9 a + 45*d^2*m 8 a + 210*d^4*m 6 a := by
  have f : (fun x : Axis => (x+d)^10) = fun x : Axis =>
      d^10*x^0 + (10*d^9)*x^1 + (45*d^8)*x^2 + (120*d^7)*x^3 + (210*d^6)*x^4 +
      (252*d^5)*x^5 + (210*d^4)*x^6 + (120*d^3)*x^7 + (45*d^2)*x^8 +
      (10*d)*x^9 + 1*x^10 := by funext x; ring
  rw [slid,f]
  simp only [channel_add,channel_term,lo.m0,lo.m1,lo.m2,lo.m3,lo.m4,lo.m5,z]
  ring

/-- Eighth moment expression with the mean displacement correction. -/
@[expose] def slice8 (r : Dyad) (t s : Triad) (x : Axis) :=
  upperE P r (core t) (core s) x - 6*((mean t-mean s)*x)^2

/-- Ninth moment expression with the mean displacement correction. -/
@[expose] def slice9 (r : Dyad) (t s : Triad) (x : Axis) :=
  let d := (mean t-mean s)*x
  upperJ P r (core t) (core s) x + 10*d*upperE P r (core t) (core s) x - 20*d^3

/-- Tenth moment expression with the mean displacement correction. -/
@[expose] def slice10 (r : Dyad) (t s : Triad) (x : Axis) :=
  let d := (mean t-mean s)*x
  upperD P r (core t) (core s) x - 6*d*upperJ P r (core t) (core s) x -
    30*d^2*upperE P r (core t) (core s) x + 30*d^4

/-- Centered wave convolution translated by the difference of means times the key. -/
@[expose] def offsetPacket (r : Dyad) (t s : Triad) (x : Axis) :=
  shift ((mean t-mean s)*x) (beamPair P r (core t) (core s) x)

theorem expand (r : Dyad) (t s : Triad) (x : Axis) :
    m 8 (offsetPacket r t s x) =
       840*gain P (core t)*gain r (core s)*(pad P r x * slice8 r t s x) ∧
    m 9 (offsetPacket r t s x) =
       756*gain P (core t)*gain r (core s)*(pad P r x * slice9 r t s x) ∧
    m 10 (offsetPacket r t s x) =
       -1260*gain P (core t)*gain r (core s)*(pad P r x * slice10 r t s x) := by
  have ct : mass (core t) = 0 := centered _
  have cs : mass (core s) = 0 := centered _
  have lowset : Below (beamPair P r (core t) (core s) x) := below (low _ _ _) (low _ _ _)
  obtain ⟨a,z⟩ := initial ct cs P r x
  obtain ⟨b,c,d⟩ := high ct cs P r x
  unfold offsetPacket
  refine ⟨?_,?_,?_⟩
  · rw [tail8 lowset z,a,b,slice8]
    ring
  · rw [tail9 lowset z,a,b,c,slice9]
    ring
  · rw [tail10 lowset z,a,b,c,d,slice10]
    ring

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Moment
end
