module

public import Cyc22L198CovectorOverlap
public import Cyc22L198OneGauge

public section

namespace RF.CyclicRootRoles.At22.Overlap
open scoped BigOperators Classical
noncomputable section
variable {h : Weight} {i : G} {m n : Mark}
variable {T : Type} [CommRing T]

/- Here B·f(C_n) is the actual unnormalized covector coordinate.
   In the moving algebra its inverse factor is not a constant. -/

theorem g_local {z : Pair} (src : atBoundary h i m z) (one : localUnitLength h i m z) :
    ∃ D : Ambient, ev z D ≠ 0 ∧ D*gVar ∈ special h i m := by
  obtain ⟨a, ⟨D,hD,kill⟩, _⟩ := one gVar 1 (by rw [map_one]; exact one_ne_zero)
  have test := src.2.2 _ kill
  rw [map_mul, map_sub, map_mul, MvPolynomial.eval_C, map_one, mul_one] at test
  have eq : ev z gVar = a :=
    sub_eq_zero.mp ((mul_eq_zero.mp test).resolve_left hD)
  have hz : ev z gVar = 0 := by
    rw [ev, gVar, MvPolynomial.eval_X]; rfl
  have az := eq.symm.trans hz
  refine ⟨D,hD,?_⟩
  rwa [az, map_zero, zero_mul, sub_zero] at kill

end
end RF.CyclicRootRoles.At22.Overlap

namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Transfer.Residue
open scoped Classical
open RF.CyclicRootRoles.At22 (zeta atBoundary localUnitLength gVar)
open RF.CyclicRootRoles.At22.FixChart (alpha beta speed)
open RF.CyclicRootRoles.At22.Overlap (ev repaint g_local)
noncomputable section
variable {k : ↥(roster zeta)} {h w a : G → ℂ} (c : Choice zeta k h w) (j : G)

/-- Marked vector pair with the dual coordinates normalized at a frequency position. -/
@[expose] def rightPair : RF.CyclicRootRoles.At22.Pair :=
  (fun i => (alpha c)⁻¹ * wave zeta w i,
   Sum.elim (fun i => (u0 zeta h j)⁻¹ * h i)
     (fun l => (u0 zeta h j)⁻¹ * u0 zeta h l))

/-- Ratio between the chart normalization and the selected frequency value. -/
@[expose] def rate : ℂ := beta c * (u0 zeta h j)⁻¹

theorem change_rate (x : ℂ) :
    rate c j * ((beta c)⁻¹ * x) = (u0 zeta h j)⁻¹ * x := by
  have nz : beta c ≠ 0 := c.nzD
  rw [rate, mul_mul_mul_comm, mul_inv_cancel₀ nz, one_mul]

theorem right_address :
    repaint (originalPair c) (rate c j) = rightPair c j := by
  apply Prod.ext
  · rfl
  funext m
  rcases m with i | l
  · exact change_rate c j (h i)
  exact change_rate c j (u0 zeta h l)

theorem frequency_mark (data : radialData zeta k h w a)
    (b : charge c ≠ 0) (hj : u0 zeta h j ≠ 0) :
    atBoundary (speed c) c.L (.inr j) (rightPair c j) ∧
    localUnitLength (speed c) c.L (.inr j) (rightPair c j) ∧
    ∃ D : RF.CyclicRootRoles.At22.Ambient, ev (rightPair c j) D ≠ 0 ∧
      D*gVar ∈ RF.CyclicRootRoles.At22.special (speed c) c.L (.inr j) := by
  obtain ⟨point, one, _⟩ := one_mark c data b
  have norm : rate c j * (originalPair c).2 (.inr j) = 1 :=
    (change_rate c j (u0 zeta h j)).trans (inv_mul_cancel₀ hj)
  have hit := RF.CyclicRootRoles.At22.Overlap.forward (n := .inr j) point norm
  have localOne := (RF.CyclicRootRoles.At22.Overlap.length_iff (n := .inr j) point norm).mp one
  rw [right_address] at hit localOne
  exact ⟨hit, localOne, g_local hit localOne⟩

end
end Cyc22.LengthInterface.Erasure.Moving.Patch.Transfer.Residue
