module

public import Cyc22BandEightConstantOppositeScale

import Mathlib.Algebra.Field.ZMod

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open AdjFold.Twelve (opp)
open Legendre.Kary.Signed.C22PrimeNewton (primeFact)

noncomputable section

namespace BandEight.ConstantRows

attribute [local instance] primeFact

/-- Only literal original keys: the remaining two are the actual finite-set
difference in the opposite coset, not an arbitrary scale. -/
structure OppositeFrame (V : Shore) where
  /-- Parity carrying a full level of the column mask. -/
  beta : Fin 2
  /-- Center common to the two opposite levels. -/
  o : K
  /-- Level parameter on the major parity. -/
  eps : K
  /-- First column residue on the minor parity. -/
  x : K
  /-- Second column residue on the minor parity. -/
  y : K
  /-- Third column residue on the minor parity. -/
  z : K
  /-- First unused residue on the opposite level. -/
  d : K
  /-- Second unused residue on the opposite level. -/
  e : K
  major : keys V beta = level o eps
  minor : keys V (opp beta) = {x,y,z}
  other : level o (-eps) \ keys V (opp beta) = {d,e}
  xy : x ≠ y
  xz : x ≠ z
  yz : y ≠ z
  scale_ne :
    (((x-o)+(y-o)+(z-o))^2-((x-o)*(y-o)+(x-o)*(z-o)+(y-o)*(z-o)))*(-2*eps) ≠ 0

/-- Sum of the three centered minor residues. -/
@[expose] def OppositeFrame.s {V : Shore} (w : OppositeFrame V) : K :=
  (w.x-w.o)+(w.y-w.o)+(w.z-w.o)

/-- Sum of pairwise products of the centered minor residues. -/
@[expose] def OppositeFrame.p {V : Shore} (w : OppositeFrame V) : K :=
  (w.x-w.o)*(w.y-w.o)+(w.x-w.o)*(w.z-w.o)+(w.y-w.o)*(w.z-w.o)

/-- Negative twice the major level parameter. -/
@[expose] def OppositeFrame.v {V : Shore} (w : OppositeFrame V) : K := -2*w.eps

/-- Moment of the centered minor triple with the opposite-level scale. -/
@[expose] def OppositeFrame.m {V : Shore} (w : OppositeFrame V) (j : ℕ) : K :=
  moment (w.x-w.o) (w.y-w.o) (w.z-w.o) w.v j

/-- Choice of an opposite-level frame for a constant column mask. -/
noncomputable def originalOppositeFrame {V : Shore}
    (hV : V ∈ ConstantColumns.columns) : OppositeFrame V := by
  classical
  have h : Nonempty (OppositeFrame V) := by
    obtain ⟨b,o,eps,x,y,z,d,e,mc,mn,others,xy,xz,yz,nz⟩ := opposite_scale hV
    exact ⟨⟨b,o,eps,x,y,z,d,e,mc,mn,others,xy,xz,yz,nz⟩⟩
  exact Classical.choice h

private theorem centered_ne {a b o : K} (h : a ≠ b) : a-o ≠ b-o := by
  intro e
  apply h
  simpa using congrArg (fun t : K => t+o) e

theorem OppositeFrame.moments {V : Shore} (w : OppositeFrame V) :
    w.m 0 = 0 ∧ w.m 1 = 0 ∧ w.m 2 = w.v ∧
      w.m 3 = w.s*w.v ∧ w.m 4 = (w.s^2-w.p)*w.v := by
  exact low_moments _ _ _ _ (centered_ne w.xy) (centered_ne w.xz) (centered_ne w.yz)

end BandEight.ConstantRows

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
