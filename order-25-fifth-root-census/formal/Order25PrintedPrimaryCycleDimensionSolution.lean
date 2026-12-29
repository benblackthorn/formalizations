module

public import Order25PrintedPrimaryCycleDimensionStatement
public import Order25PrintedWeightedCycle
public import Order25GapPairFourierFixedDimension
import Order25SpectrumSolution
import Order25LinesTone

/-! Count fixed modes at the primary embedding and test the closing edge in the cycle formula.
-/

public section
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapData

open scoped BigOperators Classical
open GapPair.Projected.FourierRigidity
  (along charge routedSuccessor routedSuccessor_read printedT1 printedT1_read
    printedT1_cycle_nontrivial_iff printedT1CycleOne)
open GapPair.BerezinNorm
  (fixedAt primary_fourier_fixed_dimension primary_fourier_real_dimensions)
open Order25.WeightedOrbit (Solutions orbitNext orbitNext_val orderedOrbit)

private theorem primary_step_read (π : ProfileData.Directions) (z : Grid) :
    printedT1 π z = primaryFrequencyStep π z := by
  rw [printedT1_read,← routedSuccessor_read]
  rcases z with ⟨⟨s,k⟩,⟨x,e⟩⟩
  let r := (π k).symm (π k s+e)
  let j := k+x
  change ((r,j),(j-k,π j r-π j s)) = ((r,j),(x,π j r-π j s))
  rw [show j-k=x by dsimp [j]; ring]

private theorem primary_gain_read (π : ProfileData.Directions) (D : PhaseTable) (z : Grid) :
    primaryFrequencyGain π D z = charge π D z := by
  have h : GapPair.Projected.General.advance π z.1 z.2 = (primaryFrequencyStep π z).1 :=
    congrArg Prod.fst ((printedT1_read π z).symm.trans (primary_step_read π z))
  unfold charge primaryFrequencyGain
  rw [h]
  unfold GapPair.Projected.General.toll
  ring

private theorem primary_cycleSpace_read (π : ProfileData.Directions) (D : PhaseTable) (z : Grid) :
    primaryCycleFixed (printedT1 π) π D z =
      Solutions (orbitNext (printedT1 π) z) (fun y => Lines.tone (charge π D y.val)) := by
  let p := printedT1 π
  let Q := Solutions (orbitNext p z) (fun y => Lines.tone (charge π D y.val))
  have e : {v : PrimaryCycleSites p z → ℂ | ∀ y : PrimaryCycleSites p z,
      v y = phase (primaryFrequencyGain π D y.val) *
        v ⟨p y.val,y.property.apply_right⟩} = (↑Q : Set (PrimaryCycleSites p z → ℂ)) := by
    ext v
    change (∀ y : PrimaryCycleSites p z, v y = phase (primaryFrequencyGain π D y.val) *
      v ⟨p y.val,y.property.apply_right⟩) ↔
      ∀ y : PrimaryCycleSites p z, v y = Lines.tone (charge π D y.val) * v (orbitNext p z y)
    have h (y : PrimaryCycleSites p z) :
        (⟨p y.val,y.property.apply_right⟩ : PrimaryCycleSites p z) = orbitNext p z y :=
      Subtype.ext (orbitNext_val p z y).symm
    simp only [h,primary_gain_read]
  change Submodule.span ℂ {v : PrimaryCycleSites p z → ℂ |
    ∀ y, v y = phase (primaryFrequencyGain π D y.val) *
      v ⟨p y.val,y.property.apply_right⟩} = Q
  rw [e,Submodule.span_eq]

private theorem primary_charge_read (π : ProfileData.Directions) (D : PhaseTable) (z : Grid) :
    let C := orderedOrbit (printedT1 π) z
    (∑ i : Fin (C.1+1), charge π D (C.2.site i).val) =
      primaryCycleCharge (printedT1 π) π D z := by
  let C := orderedOrbit (printedT1 π) z
  change (∑ i : Fin (C.1+1), charge π D (C.2.site i).val) = _
  calc
    _ = ∑ y : PrimaryCycleSites (printedT1 π) z, charge π D y.val :=
      Equiv.sum_comp C.2.site (fun y : PrimaryCycleSites (printedT1 π) z => charge π D y.val)
    _ = _ := by simp only [primaryCycleCharge,primary_gain_read]

/-- Original T₁ cycles, plus the distinct full fixed-space and dephased
real dimensions for an arbitrary original BH table with the given polynomial. -/
theorem printed_primary_cycle_dimension_native :
    (∀ π : ProfileData.Directions, ∃ p : Equiv.Perm Grid,
      (∀ z, p z = primaryFrequencyStep π z) ∧
      ∀ D z,
        ((∃ v : ↥(primaryCycleFixed p π D z), v ≠ 0) ↔ primaryCycleCharge p π D z = 0) ∧
        (primaryCycleCharge p π D z = 0 → Module.finrank ℂ ↥(primaryCycleFixed p π D z) = 1)) ∧
    (∀ A : EMatrix, isButson A → (angular A 1).charpoly = fourier →
      Module.finrank ℂ ↥(fixedAt A 1) = 145 ∧ defect ℝ A = 96) := by
  constructor
  · intro π
    refine ⟨printedT1 π,primary_step_read π,?_⟩
    intro D z
    rw [primary_cycleSpace_read]
    refine ⟨?_,?_⟩
    · rw [← primary_charge_read π D z]
      exact printedT1_cycle_nontrivial_iff π D z
    · intro h
      have h' := (primary_charge_read π D z).trans h
      let E := printedT1CycleOne π D z h'
      rw [E.finrank_eq,CommSemiring.finrank_self]
  · intro A h hf
    exact ⟨primary_fourier_fixed_dimension A h hf,(primary_fourier_real_dimensions A h hf).2⟩

theorem printedPrimaryCycleAndDimension : printedPrimaryCycleAndDimensionClaim :=
  printed_primary_cycle_dimension_native

-- A genuine charged primary cycle on the original constant direction.
-- Here the coordinates (x,-d) are (1,1), so (s,k)=(t,t) advances by one.
private def probeSite (t : F) : Grid := ((t,t),(1,1))
private abbrev probePerm : Equiv.Perm Grid := printedT1 ProfileData.plain
private def probeOffset : PhaseTable := fun i => if i = (4,0) then 1 else 0

private theorem probe_step (t : F) : probePerm (probeSite t) = probeSite (t+1) := by
  rw [primary_step_read]
  change (((t+1,t+1),(1,(t+1)-t)) : Grid) = ((t+1,t+1),(1,1))
  rw [show (t+1)-t = 1 by ring]

private theorem probe_pow (n : ℕ) :
    (probePerm ^ n) (probeSite 0) = probeSite (n : F) := by
  induction n with
  | zero => rw [pow_zero,Equiv.Perm.one_apply,Nat.cast_zero]
  | succ n ih => rw [pow_succ',Equiv.Perm.mul_apply,ih,probe_step,Nat.cast_succ]

private def probeCycle : F ≃ PrimaryCycleSites probePerm (probeSite 0) where
  toFun t := ⟨probeSite t, ⟨(t.val : ℤ), by
    rw [zpow_natCast,probe_pow,ZMod.natCast_zmod_val]⟩⟩
  invFun y := y.val.1.1
  left_inv _ := rfl
  right_inv y := by
    obtain ⟨n,e⟩ := y.property.exists_nat_pow_eq
    rw [probe_pow] at e
    apply Subtype.ext
    change probeSite y.val.1.1 = y.val
    rw [← e]; rfl

private theorem probe_charge (t : F) :
    primaryFrequencyGain ProfileData.plain probeOffset (probeSite t) =
      if t = 4 then 1 else 0 :=
  (show ∀ t : F, primaryFrequencyGain ProfileData.plain probeOffset (probeSite t) =
    if t = 4 then 1 else 0 by decide) t

private theorem probe_sum :
    primaryCycleCharge probePerm ProfileData.plain probeOffset (probeSite 0) = 1 := by
  unfold primaryCycleCharge
  calc
    _ = ∑ t : F, primaryFrequencyGain ProfileData.plain probeOffset (probeSite t) :=
      (Equiv.sum_comp probeCycle
        (fun y : PrimaryCycleSites probePerm (probeSite 0) =>
          primaryFrequencyGain ProfileData.plain probeOffset y.val)).symm
    _ = 1 := by
      simp only [probe_charge]
      exact Fintype.sum_ite_eq' (4 : F) (fun _ => (1 : F))

private theorem probe_closing_charge :
    primaryFrequencyGain ProfileData.plain probeOffset (probePerm.symm (probeSite 0)) = 1 := by
  have step : probePerm (probeSite 4) = probeSite 0 := by
    rw [probe_step,show (4:F)+1 = 0 by decide]
  have e : probePerm.symm (probeSite 0) = probeSite 4 := by
    rw [← step,Equiv.symm_apply_apply]
  rw [e,probe_charge,ite_eq_left rfl]

/-- A literal five-point primary cycle charged only on its closing edge,
and a literal original Butson input with the required Fourier polynomial. -/
theorem printedPrimaryCycleAndDimension_literals :
    (∃ π : ProfileData.Directions, ∃ p : Equiv.Perm Grid, ∃ D z,
      (∀ y, p y = primaryFrequencyStep π y) ∧
      Nat.card (PrimaryCycleSites p z) = 5 ∧
      primaryCycleCharge p π D z = 1 ∧
      primaryFrequencyGain π D (p.symm z) = 1 ∧
      ¬ (∃ v : ↥(primaryCycleFixed p π D z), v ≠ 0)) ∧
    (∃ A : EMatrix, isButson A ∧ (angular A 1).charpoly = fourier ∧
      Module.finrank ℂ ↥(fixedAt A 1) = 145 ∧ defect ℝ A = 96) := by
  constructor
  · obtain ⟨p,hp,hC⟩ := printedPrimaryCycleAndDimension.1 ProfileData.plain
    have e : p = probePerm := Equiv.ext fun y =>
      (hp y).trans (primary_step_read ProfileData.plain y).symm
    subst p
    have count : Nat.card (PrimaryCycleSites probePerm (probeSite 0)) = 5 :=
      (Nat.card_congr probeCycle.symm).trans (Nat.card_eq_fintype_card.trans (ZMod.card 5))
    refine ⟨ProfileData.plain,probePerm,probeOffset,probeSite 0,hp,count,
      probe_sum,probe_closing_charge,?_⟩
    intro h
    have bad := (hC probeOffset (probeSite 0)).1.mp h
    rw [probe_sum] at bad
    exact (show (1 : F) ≠ 0 by decide) bad
  · let A : EMatrix := SixTables.member 0
    have w := (Spectra.answer.2.2.1 (0 : Fin 6)).1
    have hb : isButson A := w.1.1
    have hf : (angular A 1).charpoly = fourier := w.2
    exact ⟨A,hb,hf,(printed_primary_cycle_dimension_native.2 A hb hf)⟩

/-- The purported rule with the last edge deleted predicts a nonzero
direction on this same original charged cycle, which is impossible. -/
theorem omitted_primary_closing_edge_refuted :
    ¬ (∀ π : ProfileData.Directions, ∃ p : Equiv.Perm Grid,
      (∀ z, p z = primaryFrequencyStep π z) ∧ ∀ D z,
      (∃ v : ↥(primaryCycleFixed p π D z), v ≠ 0) ↔
        primaryCycleCharge p π D z - primaryFrequencyGain π D (p.symm z) = 0) := by
  intro alternative
  obtain ⟨p,hp,hCycle⟩ := alternative ProfileData.plain
  have e : p = probePerm := Equiv.ext fun y =>
    (hp y).trans (primary_step_read ProfileData.plain y).symm
  subst p
  have h : ∃ v :
      ↥(primaryCycleFixed probePerm ProfileData.plain probeOffset (probeSite 0)), v ≠ 0 :=
    (hCycle probeOffset (probeSite 0)).mpr (by rw [probe_sum,probe_closing_charge,sub_self])
  obtain ⟨q,hq,hCorrect⟩ := printed_primary_cycle_dimension_native.1 ProfileData.plain
  have e : q = probePerm := Equiv.ext fun y =>
    (hq y).trans (primary_step_read ProfileData.plain y).symm
  subst q
  have bad := (hCorrect probeOffset (probeSite 0)).1.mp h
  rw [probe_sum] at bad
  exact (show (1 : F) ≠ 0 by decide) bad

end LegendrePairs.Order25.FifthCensus.GapData
end
