module

public import Cyc22PrimeField
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

public section

namespace RF.Central11.W8Nested

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

/-- Quartic forced by the actual leading relative coefficient:
d1=t, d2=x, d4=z, d3=-h*(1+x+z)-t. -/
@[expose] def forcedQuartic (t x z h u : K) : K :=
  u^4-t*u^3+x*u^2+(h*(1+x+z)+t)*u+z

/-- Roots of the forced quartic in the field of eleven elements. -/
@[expose] def forcedRoots (t x z h : K) : Finset K :=
  Finset.univ.filter (fun u => forcedQuartic t x z h u = 0)

/-- Four roots avoiding the centre and both unit signs, with the centre also avoiding them. -/
@[expose] def validRoots (t x z h : K) : Prop :=
  (forcedRoots t x z h).card=4 ∧
    h≠1 ∧ h≠-1 ∧
    ∀ u : K, u ∈ forcedRoots t x z h → u≠1 ∧ u≠-1 ∧ u≠h

instance (t x z h : K) : Decidable (validRoots t x z h) := by
  unfold validRoots
  infer_instance

/-- Relative order four and six reduce to these five small scalar gates
for the non-progression symmetric row types. The progression code
(p2,p4)=(2,9) is treated uniformly by factorization. -/
@[expose] def symP2 (i : Fin 5) : K :=
  match i.val with
  | 0 => 9
  | 1 => 4
  | 2 => 8
  | 3 => 10
  | _ => 3

/-- Fourth symmetric coefficient in each symmetric case. -/
@[expose] def symP4 (i : Fin 5) : K :=
  match i.val with
  | 0 => 3
  | 1 => 1
  | 2 => 1
  | 3 => 5
  | _ => 4

/-- Fourth-degree condition specialized to each symmetric case. -/
@[expose] def symD4 (i : Fin 5) (w x : K) : K :=
  match i.val with
  | 0 => 3*x-w-3
  | 1 => -3*x-4*w-5
  | 2 => 2*x+3*w+4
  | 3 => -3*x+w-1
  | _ => 3*w-3

/-- Sixth-degree condition specialized to each symmetric case. -/
@[expose] def symGate6 (i : Fin 5) (w x : K) : K :=
  match i.val with
  | 0 => 2*x^2+2*x*w-3*x+2*w^2-3*w+4
  | 1 => -5*x^2+4*x*w+3*x+2*w^2-3*w-4
  | 2 => -4*x*w+4*x+3*w^2-5*w+2
  | 3 => -4*x*w+x+5*w^2+2*w+4
  | _ => -4*x^2+2*x*w+2*x-4*w^2-4*w-1

/-- The literal scalar solutions of the five degree-at-most-two
equations and the forced quartic root conditions. No row mask appears. -/
@[expose] def symScalarSolutions (i : Fin 5) : Finset (K × K) :=
  match i.val with
  | 0 => {(3,4),(8,4)}
  | 1 => {(3,1),(8,1),(4,3),(7,3)}
  | 2 => ∅
  | 3 => {(4,5),(7,5),(5,5),(6,5)}
  | _ => {(1,9),(10,9),(4,3),(7,3)}

private theorem symScalar0 (t x : K) :
    t ≠ 0 → symGate6 0 (t*t) x=0 →
    validRoots t x (symD4 0 (t*t) x) (5*t*symP2 0) →
    (t,x) ∈ symScalarSolutions 0 := by
  revert t x
  decide +kernel

private theorem symScalar1 (t x : K) :
    t ≠ 0 → symGate6 1 (t*t) x=0 →
    validRoots t x (symD4 1 (t*t) x) (5*t*symP2 1) →
    (t,x) ∈ symScalarSolutions 1 := by
  revert t x
  decide +kernel

private theorem symScalar2 (t x : K) :
    t ≠ 0 → symGate6 2 (t*t) x=0 →
    validRoots t x (symD4 2 (t*t) x) (5*t*symP2 2) →
    (t,x) ∈ symScalarSolutions 2 := by
  revert t x
  decide +kernel

private theorem symScalar3 (t x : K) :
    t ≠ 0 → symGate6 3 (t*t) x=0 →
    validRoots t x (symD4 3 (t*t) x) (5*t*symP2 3) →
    (t,x) ∈ symScalarSolutions 3 := by
  revert t x
  decide +kernel

private theorem symScalar4 (t x : K) :
    t ≠ 0 → symGate6 4 (t*t) x=0 →
    validRoots t x (symD4 4 (t*t) x) (5*t*symP2 4) →
    (t,x) ∈ symScalarSolutions 4 := by
  revert t x
  decide +kernel

theorem symmetric_scalar_necessary (i : Fin 5) (t x : K)
    (ht : t≠0) (h6 : symGate6 i (t*t) x=0)
    (valid : validRoots t x (symD4 i (t*t) x) (5*t*symP2 i)) :
    (t,x) ∈ symScalarSolutions i := by
  fin_cases i
  · exact symScalar0 t x ht h6 valid
  · exact symScalar1 t x ht h6 valid
  · exact symScalar2 t x ht h6 valid
  · exact symScalar3 t x ht h6 valid
  · exact symScalar4 t x ht h6 valid

/-- The asymmetric p2=6 code's two actual higher necessary scalar
equations differ by the nonzero constant eight. -/
theorem asym6_impossible (w : K) (h5 : -4*w^2+5*w+4=0)
    (h6 : -4*w^2+5*w-4=0) : False := by
  have h : (8:K)=0 := calc
    _ = (-4*w^2+5*w+4)-(-4*w^2+5*w-4) := by ring
    _ = 0 := by rw [h5,h6,sub_self]
  exact (by decide : (8:K)≠0) h

/-- The p2=7 code has w=t²=1, x=1, d4=0 and forced shared key 2t;
the actual quartic cannot meet the root-condition. -/
theorem asym7_impossible (t : K) (h : t*t=1)
    (valid : validRoots t 1 0 (2*t)) : False := by
  revert h valid
  revert t
  decide +kernel

/-- For the third asymmetric code, the two nonzero t values are the
two signs of four, and the remaining quartic is uniquely forced. -/
theorem asym9_scalar_necessary (t : K) (h : 4*(t*t)^2+2*(t*t)=0)
    (ht : t≠0) : t=4 ∨ t=7 := by
  revert h ht
  revert t
  decide +kernel

end RF.Central11.W8Nested
