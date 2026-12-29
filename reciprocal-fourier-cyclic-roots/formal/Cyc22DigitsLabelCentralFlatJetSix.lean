module

public import Cyc22DigitsLabelCentralFlatJetMinors
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- The six weighted moments of 1, S, P, S², SP, S³, in
this order. S=a+b and P=ab are the shared frequency keys. -/
structure Six where
  /-- Constant component of the six-term moment vector. -/
  w : F
  /-- Sum component of the six-term moment vector. -/
  s : F
  /-- Product component of the six-term moment vector. -/
  p : F
  /-- Squared sum component of the six-term moment vector. -/
  ss : F
  /-- Sum times product component of the six-term moment vector. -/
  sp : F
  /-- Cubed sum component of the six-term moment vector. -/
  sss : F

/-- Six specified two-by-two minors of the moment sequence. -/
abbrev sixOf (N : Keys) : Six :=
  ⟨minor2 N 0 1, minor2 N 0 2, minor2 N 1 2,
    minor2 N 0 3 + minor2 N 1 2, minor2 N 1 3,
    minor2 N 0 4 + 2*minor2 N 1 3⟩

/-- Bilinear coordinate sum of two six-term vectors. -/
abbrev Six.dot (m k : Six) :=
  m.w*k.w + m.s*k.s + m.p*k.p + m.ss*k.ss + m.sp*k.sp + m.sss*k.sss

/-- Six node terms evaluated at the sum and product of two residues. -/
abbrev terms (a b : F) : Six :=
  ⟨1,a+b,a*b,(a+b)^2,(a+b)*(a*b),(a+b)^3⟩

theorem expand_six (k : Six) (a b : F) :
    (b-a)^2 * (terms a b).dot k =
      k.w * minorSlot 0 1 a b + k.s * minorSlot 0 2 a b +
      (k.p+k.ss) * minorSlot 1 2 a b + k.ss * minorSlot 0 3 a b +
      (k.sp+2*k.sss) * minorSlot 1 3 a b + k.sss * minorSlot 0 4 a b := by
  simp only [Six.dot,minorSlot]
  ring

theorem edge_linear (N : Keys) (f g : F → F → F) (x : F) :
    edgeMoment N (fun a b => f a b + x*g a b) =
      edgeMoment N f + x*edgeMoment N g := by
  simp only [edgeMoment,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => ?_))
  ring

theorem edge_scalar (N : Keys) (f : F → F → F) (x : F) :
    edgeMoment N (fun a b => x*f a b) = x*edgeMoment N f := by
  simp only [edgeMoment,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => ?_))
  ring

theorem six_at (N : Keys) (f : Rate) (k : Six)
    (he : ∀ a b, f ![0,a,b] ![1,a,b] = (terms a b).dot k) :
    borderRate N 0 1 f = 8 * (sixOf N).dot k := by
  rw [border_weight]
  simp only [he,expand_six]
  simp only [edge_linear,edge_scalar,
    minor2_read N (i := 0) (j := 1) (by decide) (by decide),
    minor2_read N (i := 0) (j := 2) (by decide) (by decide),
    minor2_read N (i := 1) (j := 2) (by decide) (by decide),
    minor2_read N (i := 0) (j := 3) (by decide) (by decide),
    minor2_read N (i := 1) (j := 3) (by decide) (by decide),
    minor2_read N (i := 0) (j := 4) (by decide) (by decide),Six.dot]
  ring

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
