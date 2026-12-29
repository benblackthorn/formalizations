module

import Cyc22EraseBlockFlip
public import Cyc22EraseChartCut
public import Cyc22EraseOriginalReceipt

public section

/- A boundary point in one fixed gauge need not have the address
   with which that gauge was defined. Recover its own two vectors
   and show that re-marking leaves every moving equation unchanged. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Observed
open scoped BigOperators Classical

attribute [local irreducible] roster

variable {q : ℂ} {k : ↥(roster q)} {h w : G → ℂ}
variable {c : Choice q k h w}
variable (hq : IsPrimitiveRoot q 22) (p : special c →ₐ[ℂ] ℂ)
variable (hr : p (specialize (base c) (radial c)) = 0)

/-- Reflected Fourier transform of the observed primal vector. -/
abbrev rightAt (p : special c →ₐ[ℂ] ℂ) := reflected q (primalAt p)

/-- Live roster address read from the observed zero sets. -/
@[expose] def address (hq : IsPrimitiveRoot q 22) (p : special c →ₐ[ℂ] ℂ)
    (hr : p (specialize (base c) (radial c)) = 0) : ↥(roster q) :=
  ⟨(rowsOf q (primalAt p),cols q (primalAt p)),
    (Receipt.member q _ _).mpr (original_chart hq p hr).1⟩

theorem pair : Lines q (address hq p hr).val.1 (address hq p hr).val.2
    (leftAt p) (rightAt p) :=
  (original_chart hq p hr).2.1

theorem primal_read (hq : IsPrimitiveRoot q 22) (p : special c →ₐ[ℂ] ℂ) :
    wave q (rightAt p) = primalAt p := by
  rw [← wave_read]
  exact wave_inverse hq (primalAt p)

theorem dual_read (hq : IsPrimitiveRoot q 22) (p : special c →ₐ[ℂ] ℂ) (j : G) :
    dualAt p j = u0 q (leftAt p) j := by
  have sign : leftAt p = -(fwd q (dualAt p)) := by
    funext i
    rw [read_left,opposite,transposed]; rfl
  have e := congrFun (wave_reverse hq (dualAt p)) j
  change fwd q (fwd q (dualAt p)) (-j) / 22 = dualAt p j at e
  rw [u0,← wave_read,sign]
  change dualAt p j = -(readWave q (-j) (-(fwd q (dualAt p)))) / 22
  rw [map_neg,neg_neg]
  exact e.symm

theorem d_gauge (p : special c →ₐ[ℂ] ℂ) :
    leftAt p c.I = h c.I := by
  change observe p (rd (ident c) c.I) = _
  rw [normalizedD,scalar_read]

/- The scalar witness need not use the observed normalization. -/

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Observed
end
