module

public import RFT51Scaling
import Cyc22EraseLiveBillRoles
import RFT41C14LiteralRoot
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

public section

namespace RF.CyclicRootRoles.T51

/-- Finiteness of the coordinate algebra gives an actual finite list of all solutions. -/
private theorem solution_list (dim : Module.Finite ℂ Ring14) :
    ∃ s : Finset (ZMod 14 → ℂ), ListsAll s := by
  classical
  let S : Set (ZMod 14 → ℂ) := {u | (∏ i, u i) = 1 ∧
    ∀ h : ℕ, 1 ≤ h → h ≤ 13 →
      (∑ i : ZMod 14, ∏ a ∈ Finset.range h, u (i + (a : ZMod 14))) = 0}
  let ev (u : S) : MvPolynomial (ZMod 14) ℂ →ₐ[ℂ] ℂ := MvPolynomial.aeval u.val
  have kill (u : S) : relations14 ≤ RingHom.ker (ev u).toRingHom := by
    obtain ⟨p, c⟩ := u.property
    apply Ideal.span_le.mpr
    intro f hf
    rw [SetLike.mem_coe, RingHom.mem_ker]
    change ev u f = 0
    unfold ev
    rcases hf with rfl | ⟨h, lo, hi, rfl⟩
    · simp only [map_sub, map_prod, MvPolynomial.aeval_X, p, map_one, sub_self]
    · simp only [map_sum, map_prod, MvPolynomial.aeval_X, c h lo hi]
  let eval (u : S) : Ring14 →ₐ[ℂ] ℂ :=
    Ideal.Quotient.liftₐ relations14 (MvPolynomial.aeval u.val)
      (fun _ hp => RingHom.mem_ker.mp (kill u hp))
  have inj : Function.Injective eval := by
    intro u v h
    apply Subtype.ext
    funext i
    calc
      _ = MvPolynomial.aeval (R := ℂ) u.val (MvPolynomial.X i) :=
        (MvPolynomial.aeval_X _ _).symm
      _ = eval u (Ideal.Quotient.mk relations14 (MvPolynomial.X i)) := rfl
      _ = eval v (Ideal.Quotient.mk relations14 (MvPolynomial.X i)) := by rw [h]
      _ = MvPolynomial.aeval (R := ℂ) v.val (MvPolynomial.X i) := rfl
      _ = _ := MvPolynomial.aeval_X _ _
  let fin : S.Finite := Set.finite_coe_iff.mp (Finite.of_injective eval inj)
  exact ⟨fin.toFinset, fun u => fin.mem_toFinset⟩

/-- The length computation supplies a finite list to which the orbit argument applies. -/
theorem scaling_instance : ∃ s : Finset (ZMod 14 → ℂ), ListsAll s ∧ 14 ∣ s.card := by
  have fin : Module.Finite ℂ Ring14 :=
    RF.T41.Fourteen.PhysicalLength.Nonresonant.Test.Marks.order14_product_one.1
  obtain ⟨s, hs⟩ := solution_list fin
  exact ⟨s, hs, scaling_orbits s hs⟩

end RF.CyclicRootRoles.T51
