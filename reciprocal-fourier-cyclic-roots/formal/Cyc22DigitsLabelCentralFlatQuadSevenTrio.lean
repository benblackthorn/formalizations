module

public import Cyc22DigitsLabelCentralFlatQuadSevenCenterPhase

import Mathlib.Algebra.BigOperators.NatAntidiagonal

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Seven

namespace Exterior

/-- The first three coefficients only. This does not identify a
degree-six expression or claim the higher coefficients vanish. -/
structure Trio (p : Series) (a b c : F) : Prop where
  start : p.coeff 0 = a
  slope : p.coeff 1 = b
  second : p.coeff 2 = c

variable {p t : Series} {a b c d e f : F}

theorem Trio.C (u : F) : Trio (Polynomial.C u) u 0 0 := by
  constructor <;> simp [Polynomial.coeff_C]

theorem Trio.int (u : ℤ) : Trio u (u:F) 0 0 := by
  simpa only [map_intCast] using Trio.C (u:F)

theorem Trio.mul (hp : Trio p a b c) (ht : Trio t d e f) :
    Trio (p*t) (a*d) (a*e+b*d) (a*f+b*e+c*d) := by
  constructor
  · rw [Polynomial.mul_coeff_zero,hp.start,ht.start]
  · rw [Polynomial.mul_coeff_one,hp.start,hp.slope,ht.start,ht.slope]
  rw [Polynomial.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    show 2-0=2 by rfl,show 2-1=1 by rfl,show 2-2=0 by rfl]
  rw [hp.start,hp.slope,hp.second,ht.start,ht.slope,ht.second]

theorem Trio.scale (hp : Trio p a b c) (ht : Trio t d 0 0) :
    Trio (t*p) (d*a) (d*b) (d*c) := by
  simpa only [zero_mul,add_zero] using ht.mul hp

theorem Trio.even_mul (hp : Trio p a 0 c) (ht : Trio t d 0 f) :
    Trio (p*t) (a*d) 0 (a*f+c*d) := by
  simpa only [zero_mul,mul_zero,add_zero] using hp.mul ht

theorem Trio.sum {I : Type} (U : Finset I) (g : I → Series) (A B C : I → F)
    (h : ∀ i ∈ U, Trio (g i) (A i) (B i) (C i)) :
    Trio (∑ i ∈ U,g i) (∑ i ∈ U,A i) (∑ i ∈ U,B i) (∑ i ∈ U,C i) := by
  constructor
  · rw [Polynomial.finsetSum_coeff]
    exact Finset.sum_congr rfl fun i hi => (h i hi).start
  · rw [Polynomial.finsetSum_coeff]
    exact Finset.sum_congr rfl fun i hi => (h i hi).slope
  rw [Polynomial.finsetSum_coeff]
  exact Finset.sum_congr rfl fun i hi => (h i hi).second

theorem Trio.annul (hp : Trio p a b c) (h : ∀ n, n ≤ 6 → p.coeff n = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 :=
  ⟨hp.start.symm.trans (h 0 (by decide)),hp.slope.symm.trans (h 1 (by decide)),
    hp.second.symm.trans (h 2 (by decide))⟩

end Exterior

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
