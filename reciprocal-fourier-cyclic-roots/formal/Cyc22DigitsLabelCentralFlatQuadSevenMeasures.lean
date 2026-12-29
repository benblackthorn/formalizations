module

public import Cyc22DigitsLabelCentralFlatQuadSevenPairJet

import Mathlib.Algebra.BigOperators.Ring.Finset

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

/-- The unscaled three tests; label 0 is the leading equation,
and labels 1,2 are the linear and second moment tests. -/
abbrev tests (Y T : Keys) (a b c d : F) : Fin 3 → F :=
  ![1,line Y T a b,curve Y T a b c d]

/-- First three terms normalized by one, one quarter and seven sixteenths. -/
abbrev Scaled (p : Series) (u : Fin 3 → F) :=
  Trio p (u 0) (u 1 / 4) ((7/16) * u 2)

variable {p t : Series} {z : F} {u : Fin 3 → F}

theorem Scaled.times (h : Scaled p u) (h' : Trio t z 0 0) :
    Scaled (t*p) (fun i => z * u i) := by
  unfold Scaled at h ⊢
  rw [mul_div_assoc,mul_left_comm (7/16 : F)]
  exact h.scale h'

theorem Scaled.sum (g : F → Series) (U : F → Fin 3 → F)
    (h : ∀ x, Scaled (g x) (U x)) :
    Scaled (∑ x, g x) (fun i => ∑ x, U x i) := by
  unfold Scaled at *
  have hu := Trio.sum Finset.univ g (fun x => U x 0) (fun x => U x 1 / 4)
    (fun x => (7/16) * U x 2) (fun x _ => h x)
  simpa only [div_eq_mul_inv,Finset.sum_mul,Finset.mul_sum] using hu

theorem Scaled.all (h : Scaled p u) (hn : ∀ n, n ≤ 6 → p.coeff n = 0) :
    ∀ i, u i = 0 := by
  obtain ⟨a,b,c⟩ := Trio.annul h hn
  intro i
  fin_cases i
  · exact a
  · exact (div_eq_zero_iff.mp b).resolve_right (by decide)
  exact (mul_eq_zero.mp c).resolve_left (div_ne_zero (by decide) (by decide))

/-- Negative sign on the designated nodes and positive sign elsewhere. -/
abbrev mark (D J : Keys) (v : F) : F :=
  if v ∈ Low.nodes D J then -1 else 1

theorem marked (D J : Keys) (v : F) : Trio (stripeSeries D J v) (mark D J v) 0 0 := by
  by_cases h : v ∈ Low.nodes D J
  · simpa [mark,stripeSeries,h] using Trio.int (-1)
  simpa [mark,stripeSeries,h] using Trio.int 1

/-- Product of both Vandermonde factors and the moment tests. -/
abbrev swing (Y T : Keys) (x v : Row F) (i : Fin 3) :=
  vand x * vand v * tests Y T (mass x) (mass v) (moments x).q (moments v).q i

variable {Y T D J : Keys} {y t : Quartet}

theorem weights (f : Frame Y T D J)
    (hy : Separated y) (ht : Separated t)
    (iy : Indexed (slots y) Y) (it : Indexed (slots t) T) (x v : Row F) :
    Scaled (gauged y x * gauged (opposite t) v) (swing Y T x v) := by
  unfold Scaled swing
  let a := mass x
  let b := mass v
  let c := (moments x).q
  let d := (moments v).q
  change Trio _ (vand x * vand v * 1) (vand x * vand v * line Y T a b / 4)
    ((7/16)* (vand x * vand v * curve Y T a b c d))
  rw [mul_one,mul_div_assoc,mul_left_comm (7/16 : F)]
  exact coupled f hy ht iy it x v

end Exterior

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
