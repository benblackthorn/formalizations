module

public import Order25PrimaryCycleTotal
import Order25PrintedPrimaryCycleDimensionSolution

/-! Exhibit a strict drop in dimension caused by the cycle gains. -/

public section
noncomputable section



namespace LegendrePairs.Order25.FifthCensus.GapData.PrimaryProduct

open GapPair.Projected.General (letter)

/-- The total charge and the closing-edge gain of this five-cycle are
both one. The complete defect drops, not merely a restricted dimension. -/
theorem strict_drop_literal :
    ∃ π : ProfileData.Directions, ∃ p : Equiv.Perm Grid, ∃ D z,
      (∀ i, p i = primaryFrequencyStep π i) ∧
      Nat.card (PrimaryCycleSites p z) = 5 ∧
      primaryCycleCharge p π D z = 1 ∧
      primaryFrequencyGain π D (p.symm z) = 1 ∧
      defect ℝ (letter π D) < defect ℝ (letter π 0) := by
  obtain ⟨π,p,D,z,hp,hsize,hgain,hreturn,_⟩ :=
    printedPrimaryCycleAndDimension_literals.1
  obtain ⟨q,hq,hmax⟩ := zero_maximum_iff π
  have eq : q = p := Equiv.ext fun i => (hq i).trans (hp i).symm
  subst q
  refine ⟨π,p,D,z,hp,hsize,hgain,hreturn,lt_of_le_of_ne (hmax D).1 ?_⟩
  intro htie
  have bad := (hmax D).2.mp htie z
  exact (show (1 : ZMod 5) ≠ 0 by decide) (hgain.symm.trans bad)

/-- A gain-independent count of *all* primary cycles at every offset
cannot replace the zero-charge filter in the dimension formula. -/
theorem constant_profile_dimension_refuted :
    ¬ (∀ π : ProfileData.Directions, ∀ D : PhaseTable,
      defect ℝ (letter π D) = defect ℝ (letter π 0)) := by
  obtain ⟨π,_,D,_,_,_,_,_,h⟩ := strict_drop_literal
  exact fun bad => (ne_of_lt h) (bad π D)

end LegendrePairs.Order25.FifthCensus.GapData.PrimaryProduct
end
