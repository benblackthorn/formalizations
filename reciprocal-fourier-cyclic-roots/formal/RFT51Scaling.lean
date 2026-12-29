module

public import RFT51ScalingStatement
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.RingTheory.RootsOfUnity.Complex

public section

namespace RF.CyclicRootRoles.T51

/-- Scalar multiplication by the fourteenth roots of unity acts freely on the solutions. -/
theorem scaling_orbits (s : Finset (ZMod 14 → ℂ)) (hs : ListsAll s) : 14 ∣ s.card := by
  classical
  unfold ListsAll at hs
  let scale (z : rootsOfUnity 14 ℂ) (u : ↥s) : ↥s :=
    ⟨fun a => z.val.val * u.val a, by
      rw [hs]
      obtain ⟨prod, sums⟩ := (hs u.val).mp u.property
      constructor
      · have hz : z.val.val ^ 14 = 1 := by
          rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity 14 z.val).mp z.property]
          rfl
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          ZMod.card, hz, prod, one_mul]
      · intro h lo hi
        simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
        rw [← Finset.mul_sum, sums h lo hi, mul_zero]⟩
  let : MulAction (rootsOfUnity 14 ℂ) ↥s := {
    smul := scale
    one_smul := by
      intro u
      apply Subtype.ext
      funext i
      exact one_mul (u.val i)
    mul_smul := by
      intro z w u
      apply Subtype.ext
      funext i
      exact mul_assoc z.val.val w.val.val (u.val i) }
  have free (u : ↥s) : MulAction.stabilizer (rootsOfUnity 14 ℂ) u = ⊥ := by
    apply le_bot_iff.mp
    intro z hz
    have h := congrFun (congrArg Subtype.val (MulAction.mem_stabilizer_iff.mp hz)) 0
    change z.val.val * u.val 0 = u.val 0 at h
    have nz : u.val 0 ≠ 0 := by
      intro eq
      have bad := (hs u.val).mp u.property |>.1
      rw [Finset.prod_eq_zero (Finset.mem_univ 0) eq] at bad
      exact zero_ne_one bad
    show z = 1
    apply Subtype.ext
    apply Units.ext
    exact mul_right_cancel₀ nz (h.trans (one_mul _).symm)
  have count := Nat.card_congr (MulAction.selfEquivOrbitsQuotientProd free)
  rw [Nat.card_prod, Complex.card_rootsOfUnity, Nat.card_eq_fintype_card, Fintype.card_coe] at count
  exact count.symm ▸ dvd_mul_left _ _

/-- The reported numerical count cannot be the exact cardinality of the whole set. -/
theorem distinct_at_14 : DistinctAt14 := by
  intro s hs
  have dvd := scaling_orbits s hs
  exact ⟨dvd, fun h => (by decide : ¬14 ∣ 8464307) (h ▸ dvd), by decide⟩

end RF.CyclicRootRoles.T51
