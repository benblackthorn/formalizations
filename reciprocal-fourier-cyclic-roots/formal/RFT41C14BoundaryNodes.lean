module

import RFT41C14SixSplitLift
public import Cyc22EraseSplitPascal
public import RFT41C14BoundarySizing

public section

/- A and B are the disjoint bit rows (their key sets need not be
   disjoint); C and D are the two separate lists of test nodes. -/
open RF.T41.Fourteen renaming seven_root → wave_primitive

noncomputable section
namespace RF.T41.Fourteen.PhysicalLength.Nonresonant.Test.Paired
open Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint.Prime
open Polynomial
open scoped Classical
attribute [local instance] RF.T41.Fourteen.primeSeven

variable {n m k : ℕ} {q : ℂ}

/-- Injective enumeration of a given number of residues. -/
structure Cut (k : ℕ) where
  /-- Distinct residues assigned to the enumeration indices. -/
  key : Fin k → K
  inj : Function.Injective key

/-- Natural exponent of the residue at a chosen index. -/
@[expose] def Cut.pow (A : Cut k) (i : Fin k) : ℕ := (A.key i).val

theorem Cut.lt (A : Cut k) (i : Fin k) : A.pow i < 7 := ZMod.val_lt _

theorem Cut.distinct (A : Cut k) :
    Function.Injective (fun i => (A.pow i : K)) := by
  intro i j h
  change ((A.key i).val : K) = ((A.key j).val : K) at h
  rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val] at h
  exact A.inj h

theorem Cut.nodes_ne (A : Cut k) (hq : IsPrimitiveRoot q 14) :
    Function.Injective (fun i => (-q)^(A.pow i)) := by
  intro i j h
  exact A.inj (value_inj ((wave_primitive hq).pow_inj (A.lt i) (A.lt j) h))

/-- Binomial moment of the vector in the chosen residue order. -/
@[expose] def line (A : Cut k) (z : Fin k → K) (t : ℕ) :=
  ∑ i, ((A.pow i).choose t : K) * z i

theorem line_zero (A : Cut k) (z : Fin k → K)
    (h : ∀ i : Fin k, line A z i.val = 0) : z = 0 := by
  let M : Matrix (Fin k) (Fin k) K :=
    Matrix.of fun i j => ((A.pow j).choose i.val : K)
  have good : M.det ≠ 0 := pascal A.pow A.distinct M (fun _ _ => rfl)
  have inj := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr good))
  apply inj
  funext i
  change line A z i.val = ∑ j, M i j * (0:K)
  simpa using h i

/-- Newton divided difference for a power at the listed nodes. -/
@[expose] def term (C : Cut k) (i : Fin k) (a : ℕ) : ℤ[X] :=
  H (nodes C.pow) a i.val (nodes C.pow i.val)

theorem at_residue (C : Cut k) (i : Fin k) (a : ℕ) :
    aeval (1 : K) (term C i a) = (a.choose i.val : K) :=
  at_one (nodes C.pow) (node_one (p:=7) C.pow) a i.val

/-- Combined indices of the two enumerated subsets. -/
abbrev Ix := @Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Lowering.Index

/-- Two-block Newton table with a negative lower right block. -/
@[expose] def table (A : Cut n) (B : Cut m) (C : Cut n) (D : Cut m) :
    Matrix (Ix n m) (Ix n m) ℤ[X] := Matrix.of fun i j =>
  match i,j with
  | .inl u, .inl v => term C u (A.pow v)
  | .inl u, .inr v => term C u (B.pow v)
  | .inr u, .inl v => term D u (A.pow v)
  | .inr u, .inr v => -term D u (B.pow v)

end RF.T41.Fourteen.PhysicalLength.Nonresonant.Test.Paired
