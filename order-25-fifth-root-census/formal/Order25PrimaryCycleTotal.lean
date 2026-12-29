module

public import Order25PrimaryCyclePhysical
import Order25PrintedPrimaryCycleDimensionSolution
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! Determine when a phase attains the zero-offset maximum by testing every cycle product. -/

public section
noncomputable section



namespace LegendrePairs.Order25.FifthCensus.GapData.PrimaryProduct

open scoped BigOperators Classical
open _root_.Order25.ScalarCycleSums (Cycle cycleLabel cycleLabel_eq_iff)
open GapPair.Projected.General (letter)

variable (p : Equiv.Perm Grid) (π : ProfileData.Directions) (D : PhaseTable)

/-- The whole-cycle test is independent of the starting site. -/
theorem change_base {i j : Grid} (h : p.SameCycle i j) :
    primaryCycleCharge p π D i = primaryCycleCharge p π D j := by
  let e : PrimaryCycleSites p i ≃ PrimaryCycleSites p j :=
    { toFun := fun x => ⟨x.val,h.symm.trans x.property⟩
      invFun := fun x => ⟨x.val,h.trans x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Equiv.sum_comp e (fun y => primaryFrequencyGain π D y.val)

private theorem cycle_rank (z : Grid)
    (hc : ((∃ v : ↥(primaryCycleFixed p π D z), v ≠ 0) ↔ primaryCycleCharge p π D z = 0) ∧
      (primaryCycleCharge p π D z = 0 → Module.finrank ℂ ↥(primaryCycleFixed p π D z) = 1)) :
    Module.finrank ℂ ↥(primaryCycleFixed p π D z) =
      if primaryCycleCharge p π D z = 0 then 1 else 0 := by
  by_cases h : primaryCycleCharge p π D z = 0
  · rw [ite_eq_left h]
    exact hc.2 h
  · rw [ite_eq_right h]
    let S := primaryCycleFixed p π D z
    have hz (v : S) : v = 0 := by
      by_contra hv
      exact h (hc.1.mp ⟨v,hv⟩)
    let : Subsingleton S := ⟨fun v u => (hz v).trans (hz u).symm⟩
    exact Module.finrank_zero_of_subsingleton

/-- The actual original T₁ quotient, including every fixed site. The same
permutation works simultaneously for every offset, without changing π. -/
theorem counted (π : ProfileData.Directions) :
    ∃ p : Equiv.Perm Grid, (∀ i, p i = primaryFrequencyStep π i) ∧
      ∀ D : PhaseTable, defect ℝ (letter π D) + 49 =
        (Finset.univ.filter fun c : Cycle p => primaryCycleCharge p π D c.out = 0).card := by
  obtain ⟨p,hp,hc⟩ := printedPrimaryCycleAndDimension.1 π
  refine ⟨p,hp,?_⟩
  intro D
  rw [real_size_parts p π D hp,Finset.card_filter]
  change Module.finrank ℂ ((c : Cycle p) → ↥(primaryCycleFixed p π D c.out)) = _
  rw [Module.finrank_pi_fintype]
  exact Finset.sum_congr rfl fun c _ => cycle_rank p π D c.out (hc D c.out)

private theorem zero_charge (z : Grid) :
    primaryCycleCharge p π 0 z = 0 := by
  simp [primaryCycleCharge,primaryFrequencyGain]

/-- Each charged orbit removes exactly one dimension, at fixed original
labels and fixed directions. The second equality has already removed the
same 49 marked-axis dimensions from both sides. -/
theorem charged_loss (π : ProfileData.Directions) :
    ∃ p : Equiv.Perm Grid, (∀ i, p i = primaryFrequencyStep π i) ∧
      defect ℝ (letter π 0) + 49 = Fintype.card (Cycle p) ∧
      ∀ D : PhaseTable, defect ℝ (letter π D) +
        (Finset.univ.filter fun c : Cycle p => primaryCycleCharge p π D c.out ≠ 0).card =
          defect ℝ (letter π 0) := by
  obtain ⟨p,hp,hc⟩ := counted π
  have at_zero : defect ℝ (letter π 0) + 49 = Fintype.card (Cycle p) := by
    rw [hc 0]
    rw [← Finset.card_univ]
    exact Finset.card_filter_eq_iff.mpr (fun c _ => zero_charge p π c.out)
  refine ⟨p,hp,at_zero,?_⟩
  intro D
  let n := (Finset.univ.filter fun c : Cycle p => primaryCycleCharge p π D c.out ≠ 0).card
  suffices h : defect ℝ (letter π D) + n + 49 = defect ℝ (letter π 0) + 49 from
    Nat.add_right_cancel h
  rw [Nat.add_right_comm,hc D,at_zero]
  exact Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun c : Cycle p => primaryCycleCharge p π D c.out = 0)

/-- Both the upper bound and a test for equality on every original site.
No converse about rational velocities or all Butson matrices is used. -/
theorem zero_maximum_iff (π : ProfileData.Directions) :
    ∃ p : Equiv.Perm Grid, (∀ i, p i = primaryFrequencyStep π i) ∧
      ∀ D : PhaseTable,
        defect ℝ (letter π D) ≤ defect ℝ (letter π 0) ∧
        (defect ℝ (letter π D) = defect ℝ (letter π 0) ↔
          ∀ i : Grid, primaryCycleCharge p π D i = 0) := by
  obtain ⟨p,hp,_,loss⟩ := charged_loss π
  refine ⟨p,hp,?_⟩
  intro D
  have h := loss D
  constructor
  · rw [← h]
    exact Nat.le_add_right _ _
  · constructor
    · intro he i
      have e : (Finset.univ.filter fun c : Cycle p =>
          primaryCycleCharge p π D c.out ≠ 0).card = 0 := by
        rw [he] at h
        exact Nat.add_left_cancel (h.trans (Nat.add_zero _).symm)
      have q := (Finset.card_filter_eq_zero_iff.mp e) (cycleLabel p i) (Finset.mem_univ _)
      have hi : p.SameCycle (cycleLabel p i).out i :=
        (cycleLabel_eq_iff p _ _).mp (Quotient.out_eq (cycleLabel p i))
      exact (change_base p π D hi).symm.trans (not_not.mp q)
    · intro hv
      have e : (Finset.univ.filter fun c : Cycle p =>
          primaryCycleCharge p π D c.out ≠ 0).card = 0 :=
        Finset.card_filter_eq_zero_iff.mpr (fun c _ hn => hn (hv c.out))
      rw [e,Nat.add_zero] at h
      exact h

end LegendrePairs.Order25.FifthCensus.GapData.PrimaryProduct
end
