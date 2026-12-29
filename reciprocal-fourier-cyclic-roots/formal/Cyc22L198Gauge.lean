module

public import Cyc22L198Graph
public import Cyc22ErasePatch

public section

/- A single standard graph chart: x_L = c_left(I) = 1.
   The old physical gauges are α and β, both nonzero. -/
namespace RF.CyclicRootRoles.At22.FixChart
open scoped BigOperators Classical
open Cyc22.LengthInterface (roster wave)
open Cyc22.LengthInterface.Erasure.Moving (fwd dual phase away Closure toClosure)
open Cyc22.LengthInterface.Erasure.Moving.Patch
  (Choice Row Poly varAt equation relationIdeal intoBefore rho After intoAfter base)
noncomputable section
variable {k : ↥(roster zeta)} {h w : G → ℂ} (c : Choice zeta k h w)

/-- Local variables of the moving erasure patch. -/
abbrev LocalVar := Cyc22.LengthInterface.Erasure.Moving.Patch.Slot

/-- Fourier wave value at the chosen normalization site. -/
abbrev alpha := wave zeta w c.L
/-- Coefficient of the boundary relation at the chosen coordinate mark. -/
abbrev beta := h c.I

/-- Direction formed by negating the two families of perturbation coefficients. -/
@[expose] def speed : Weight :=
  Sum.elim (fun i => -c.μ i) (fun j => -c.ν j)

/-- Global moving variable corresponding to a local patch variable. -/
@[expose] def index : LocalVar → MovingSlot
  | .base => none
  | .radial => some none
  | .time i => some (some (.inl i))
  | .first i => some (some (.inr (.inl i)))
  | .second j => some (some (.inr (.inr j)))

/-- Local patch label recovered from a global moving variable. -/
@[expose] def original : MovingSlot → LocalVar
  | none => .base
  | some none => .radial
  | some (some (.inl i)) => .time i
  | some (some (.inr (.inl i))) => .first i
  | some (some (.inr (.inr j))) => .second j

theorem original_index (p : LocalVar) : original (index p) = p := by
  cases p <;> rfl

theorem index_original (p : MovingSlot) : index (original p) = p := by
  cases p with
  | none => rfl
  | some t =>
    cases t with
    | none => rfl
    | some j => rcases j with i | a | b <;> rfl

/-- Scalar change of coordinates for a single patch variable. -/
@[expose] def factor : LocalVar → ℂ
  | .base => 1
  | .radial => -(alpha c * beta c)
  | .time _ => alpha c
  | .first _ => beta c
  | .second _ => beta c

theorem unit_factor (p : LocalVar) : factor c p ≠ 0 := by
  cases p with
  | base => exact one_ne_zero
  | radial => exact neg_ne_zero.mpr (mul_ne_zero c.nzX c.nzD)
  | time i => exact c.nzX
  | first i => exact c.nzD
  | second j => exact c.nzD

/-- Polynomial substitution implementing the rescaled chart coordinates. -/
@[expose] def stretch : Poly →ₐ[ℂ] Ambient :=
  MvPolynomial.aeval fun p =>
    algebraMap ℂ Ambient (factor c p) * MvPolynomial.X (index p)

/-- Inverse polynomial substitution from moving coordinates to the local patch. -/
@[expose] def shrink : Ambient →ₐ[ℂ] Poly :=
  MvPolynomial.aeval fun i =>
    algebraMap ℂ Poly ((factor c (original i))⁻¹) * varAt (original i)

theorem pushSlot (p : LocalVar) :
    stretch c (varAt p) = algebraMap ℂ Ambient (factor c p) * MvPolynomial.X (index p) := by
  rw [stretch, varAt, MvPolynomial.aeval_X]

theorem pullSlot (j : MovingSlot) :
    shrink c (MvPolynomial.X j) =
      algebraMap ℂ Poly ((factor c (original j))⁻¹) * varAt (original j) := by
  rw [shrink, MvPolynomial.aeval_X]

theorem left (p : Poly) : shrink c (stretch c p) = p := by
  have t : (shrink c).comp (stretch c) = AlgHom.id ℂ Poly := by
    apply MvPolynomial.algHom_ext
    intro i
    change shrink c (stretch c (varAt i)) = varAt i
    rw [pushSlot, map_mul, (shrink c).commutes, pullSlot, original_index,
      ← mul_assoc, ← map_mul, mul_inv_cancel₀ (unit_factor c i), map_one, one_mul]
  exact DFunLike.congr_fun t p

theorem right (p : Ambient) : stretch c (shrink c p) = p := by
  have t : (stretch c).comp (shrink c) = AlgHom.id ℂ Ambient := by
    apply MvPolynomial.algHom_ext
    intro i
    change stretch c (shrink c (MvPolynomial.X i)) = MvPolynomial.X i
    rw [pullSlot, map_mul, (stretch c).commutes, pushSlot, index_original,
      ← mul_assoc, ← map_mul, inv_mul_cancel₀ (unit_factor c _), map_one, one_mul]
  exact DFunLike.congr_fun t p

end
end RF.CyclicRootRoles.At22.FixChart
