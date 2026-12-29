module

public import Order25PrintedFixedFibreStatement
public import Order25PhysicalCycleRank
import Order25ActorIdentity
import Order25ShiftJordan
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Data.Nat.Basic
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Isomorphisms

/-! Derive the fixed-point sum for each ordinary fibre and test it on the constant profile. -/

public section
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.ProfileData

open scoped BigOperators Classical
open Module
open Order25.RowIncidence.Geometry (Labels Line read)
open Order25.RowIncidence.Geometry.Offsets (Space)
open Order25.RowIncidence.Geometry.CountAct
  (fixedDescend clock_add idle translation at_origin idle_iff)
open Order25.RowIncidence.Geometry.CountAct.Physical
  (Board Slot phase phase_kernel phase_onto rawMove commute raw_preimage matrixAt
    physicalSlotPermutation physicalSlotPermutation_read physicalCycleSum PhysicalCycles
    cycleStripImage cycleStripImage_read physical_fixed_cokernel_dimensions
    physical_fixed_cycle_rank physical_cycle_fixed_mass physical_fixed_fibre_burnside
    physical_fixed_fibre_average)
open Order25.ScalarCycleSums (scalarCycleSum_apply)
open LegendrePairs.Order25.Lines.Orbit (Stable palette palette_read palette_eq mass)
open LegendrePairs.Order25.Lines.Orbit.Pointed (Stabilizer)
attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

private theorem read_stabilizes (L : Labels) (g : Actor) :
    Stable g L ↔ stabilizes (read L) g := by
  change L = palette (pull g (read L)) ↔ _
  have e : L = palette (pull g (read L)) ↔
      palette (pull g (read L)) = palette (read L) :=
    ⟨fun h => h.symm.trans (palette_read L).symm,
      fun h => (palette_read L).symm.trans h.symm⟩
  exact e.trans (palette_eq (pull g (read L)) (read L))

private theorem fixedSlotPerm_eq (g : Actor) : fixedSlotPerm g = physicalSlotPermutation g := by
  apply Equiv.ext
  intro i
  rw [physicalSlotPermutation_read]; rfl

private theorem fixedDifference_eq (g : Actor) : fixedDifference g = rawMove g - LinearMap.id := by
  apply LinearMap.ext
  intro X
  funext i
  change X (fixedSlotPerm g i) - X i = _
  rw [fixedSlotPerm_eq,physicalSlotPermutation_read]; rfl

theorem printed_strips_ker (L : Labels) :
    physicalFourStrips (read L) = LinearMap.ker (phase L) := by
  unfold physicalFourStrips
  have e :
      {X : PhysicalPhaseBoard | ∃ f b j h : F → F, ∀ k s,
        X (k,s) = f s + b k + k*j s + read L k s*h k} =
      (↑(LinearMap.ker (phase L)) : Set PhysicalPhaseBoard) := by
    ext X
    exact (phase_kernel L X).symm
  rw [e,Submodule.span_eq]

private def fixedPhaseIso (L : Labels) : FixedPhaseQuotient (read L) ≃ₗ[F] Space L :=
  (Submodule.quotEquivOfEq _ _ (printed_strips_ker L)).trans
    ((phase L).quotKerEquivOfSurjective (phase_onto L))

private theorem fixedPhaseIso_comp (L : Labels) :
    (fixedPhaseIso L).toLinearMap.comp (physicalFourStrips (read L)).mkQ = phase L := by
  apply LinearMap.ext
  intro X
  change fixedPhaseIso L ((physicalFourStrips (read L)).mkQ X) = phase L X
  rw [fixedPhaseIso,LinearEquiv.trans_apply,Submodule.mkQ_apply,
    Submodule.quotEquivOfEq_mk,LinearMap.quotKerEquivOfSurjective_apply_mk]

private theorem fixedPages_map (g : Actor) (L : Labels) (hs : Stable g L) :
    (fixedPages (read L) g).map (fixedPhaseIso L).toLinearMap =
      LinearMap.ker (fixedDescend g L hs - LinearMap.id) := by
  unfold fixedPages
  rw [← Submodule.map_comp,fixedPhaseIso_comp,fixedDifference_eq,printed_strips_ker]
  apply Submodule.ext
  intro z
  rw [Submodule.mem_map,LinearMap.mem_ker]
  constructor
  · rintro ⟨X,hX,rfl⟩
    change (rawMove g - LinearMap.id : Board →ₗ[F] Board) X ∈ LinearMap.ker (phase L) at hX
    exact (commute g L hs X).symm.trans (LinearMap.mem_ker.mp hX)
  · intro hz
    obtain ⟨X,hX⟩ := phase_onto L z
    refine ⟨X,?_,hX⟩
    change (rawMove g - LinearMap.id : Board →ₗ[F] Board) X ∈ LinearMap.ker (phase L)
    rw [LinearMap.mem_ker,commute g L hs X,hX]
    exact hz

private theorem fixedMovement_map (g : Actor) (L : Labels) (hs : Stable g L) :
    (fixedMovementImage (read L) g).map (fixedPhaseIso L).toLinearMap =
      LinearMap.range (fixedDescend g L hs - LinearMap.id) := by
  unfold fixedMovementImage
  rw [← Submodule.map_comp,fixedPhaseIso_comp,fixedDifference_eq,← LinearMap.range_comp]
  have e : (phase L).comp (rawMove g - LinearMap.id) =
      (fixedDescend g L hs - LinearMap.id).comp (phase L) :=
    LinearMap.ext (commute g L hs)
  rw [e,LinearMap.range_comp,LinearMap.range_eq_top.mpr (phase_onto L),Submodule.map_top]

private theorem rawExponent_matches_matrix (g : Actor) (L : Labels) (hs : Stable g L) :
    fixedRawExponent (read L) g = 25 - (matrixAt (read L) g.1 g.2.1.val g.2.2).rank := by
  let R := LinearMap.range (fixedDescend g L hs - LinearMap.id)
  let p := R.mkQ.comp (phase L)
  have onto : Function.Surjective p := R.mkQ_surjective.comp (phase_onto L)
  have hk : LinearMap.ker p =
      physicalFourStrips (read L) ⊔ LinearMap.range (fixedDifference g) := by
    change LinearMap.ker (R.mkQ.comp (phase L)) = _
    rw [LinearMap.ker_comp,Submodule.ker_mkQ,printed_strips_ker,fixedDifference_eq]
    exact raw_preimage g L hs
  have ed := p.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,hk,
    Order25.RowIncidence.Geometry.CountAct.Physical.raw_dimensions.1] at ed
  have e : finrank F (Space L ⧸ R) = fixedRawExponent (read L) g :=
    Nat.eq_sub_of_add_eq ed
  exact e.symm.trans (physical_fixed_cokernel_dimensions g L hs).2

private theorem fixedCycleScalars_eq (g : Actor) (X : Board) :
    fixedCycleScalars (physicalSlotPermutation g) X = physicalCycleSum g X := by
  funext c
  exact (scalarCycleSum_apply (physicalSlotPermutation g) X c).symm

private theorem fixedCycleStrips_eq (g : Actor) (L : Labels) :
    fixedCycleStrips (physicalSlotPermutation g) (read L) = cycleStripImage g L := by
  unfold fixedCycleStrips
  have e :
      {z | ∃ X ∈ physicalFourStrips (read L),
        fixedCycleScalars (physicalSlotPermutation g) X = z} =
      (↑(cycleStripImage g L) : Set (PhysicalCycles g → F)) := by
    ext z
    change (∃ X ∈ physicalFourStrips (read L),
      fixedCycleScalars (physicalSlotPermutation g) X = z) ↔ z ∈ cycleStripImage g L
    rw [cycleStripImage_read]
    constructor
    · rintro ⟨X,hX,eX⟩
      rw [printed_strips_ker] at hX
      obtain ⟨f,b,j,h,hh⟩ := (phase_kernel L X).mp hX
      have hXt : X = fun i : Slot => f i.2 + b i.1 + i.1*j i.2 + read L i.1 i.2*h i.1 :=
        funext fun i => hh i.1 i.2
      rw [fixedCycleScalars_eq,hXt] at eX
      exact ⟨f,b,j,h,eX⟩
    · rintro ⟨f,b,j,h,eX⟩
      let X : Board := fun i => f i.2 + b i.1 + i.1*j i.2 + read L i.1 i.2*h i.1
      have hX : X ∈ physicalFourStrips (read L) := by
        rw [printed_strips_ker]
        exact (phase_kernel L X).mpr ⟨f,b,j,h,fun _ _ => rfl⟩
      exact ⟨X,hX,(fixedCycleScalars_eq g X).trans eX⟩
  rw [e,Submodule.span_eq]

private theorem cycleRank_read (g : Actor) (L : Labels) :
    Nat.card (FixedCycleTag (fixedSlotPerm g)) -
      finrank F (fixedCycleStrips (fixedSlotPerm g) (read L)) =
    Nat.card (PhysicalCycles g) - finrank F (cycleStripImage g L) := by
  rw [fixedSlotPerm_eq,fixedCycleStrips_eq]

private theorem printed_burnside (L : Labels) :
    ((∑ a : OriginalStableActors (read L), (5 : ℕ) ^ fixedRawExponent (read L) a.val) =
      Nat.card (OriginalStableActors (read L)) * Nat.card (OriginalOrdinaryFibre (read L))) ∧
    ((∑ a : OriginalStableActors (read L), (5 : ℕ) ^ fixedRawExponent (read L) a.val) /
      Nat.card (OriginalStableActors (read L)) = Nat.card (OriginalOrdinaryFibre (read L))) := by
  let e : OriginalStableActors (read L) ≃ Stabilizer L :=
    Equiv.subtypeEquivRight (fun g => (read_stabilizes L g).symm)
  have hsum :
      (∑ a : OriginalStableActors (read L), (5 : ℕ) ^ fixedRawExponent (read L) a.val) =
      ∑ a : Stabilizer L, (5 : ℕ) ^
        (25 - (matrixAt (read L) a.val.1 a.val.2.1.val a.val.2.2).rank) := by
    calc
      _ = ∑ a : OriginalStableActors (read L), (5 : ℕ) ^
          (25 - (matrixAt (read L) a.val.1 a.val.2.1.val a.val.2.2).rank) := by
        apply Finset.sum_congr rfl
        intro a _
        exact congrArg (fun n : ℕ => 5^n)
          (rawExponent_matches_matrix a.val L ((read_stabilizes L a.val).mpr a.property))
      _ = _ := Equiv.sum_comp e (fun a : Stabilizer L => (5 : ℕ) ^
        (25 - (matrixAt (read L) a.val.1 a.val.2.1.val a.val.2.2).rank))
  rw [hsum,Nat.card_congr e]
  exact ⟨physical_fixed_fibre_burnside L,physical_fixed_fibre_average L⟩

/-- Both original expressions for the fixed-fibre exponent on one
labelled stable actor, plus the exact original local Burnside average. -/
theorem printed_fixed_fibre_native (L : Labels) :
    (∀ g : Actor, stabilizes (read L) g →
      finrank F (fixedPages (read L) g) = fixedRawExponent (read L) g ∧
      finrank F (FixedPhaseQuotient (read L) ⧸ fixedMovementImage (read L) g) =
        fixedRawExponent (read L) g ∧
      fixedRawExponent (read L) g = Nat.card (FixedCycleTag (fixedSlotPerm g)) -
        finrank F (fixedCycleStrips (fixedSlotPerm g) (read L)) ∧
      Nat.card ↥(fixedPages (read L) g) =
        5 ^ (Nat.card (FixedCycleTag (fixedSlotPerm g)) -
          finrank F (fixedCycleStrips (fixedSlotPerm g) (read L)))) ∧
    (((∑ a : OriginalStableActors (read L), (5 : ℕ) ^ fixedRawExponent (read L) a.val) =
      Nat.card (OriginalStableActors (read L)) * Nat.card (OriginalOrdinaryFibre (read L))) ∧
    ((∑ a : OriginalStableActors (read L), (5 : ℕ) ^ fixedRawExponent (read L) a.val) /
      Nat.card (OriginalStableActors (read L)) = Nat.card (OriginalOrdinaryFibre (read L)))) := by
  refine ⟨?_,printed_burnside L⟩
  intro g hg
  let hs := (read_stabilizes L g).mpr hg
  let E := fixedPhaseIso L
  let EF := E.ofSubmodules _ _ (fixedPages_map g L hs)
  let EM := E.ofSubmodules _ _ (fixedMovement_map g L hs)
  have hRank := rawExponent_matches_matrix g L hs
  have hCycle := cycleRank_read g L
  have hd := physical_fixed_cokernel_dimensions g L hs
  have hn := physical_cycle_fixed_mass g L hs
  refine ⟨EF.finrank_eq.trans (hd.1.trans hRank.symm),?_,?_,?_⟩
  · have hq :
        finrank F (FixedPhaseQuotient (read L) ⧸ fixedMovementImage (read L) g) =
        finrank F (Space L ⧸ LinearMap.range (fixedDescend g L hs - LinearMap.id)) := by
      rw [Submodule.finrank_quotient (fixedMovementImage (read L) g),
        Submodule.finrank_quotient (LinearMap.range (fixedDescend g L hs - LinearMap.id)),
        E.finrank_eq,EM.finrank_eq]
    exact hq.trans (hd.2.trans hRank.symm)
  · exact hRank.trans ((physical_fixed_cycle_rank g L hs).trans hCycle.symm)
  · exact (Nat.card_congr EF.toEquiv).trans
      (hn.1.trans (congrArg (fun n : ℕ => 5^n) hCycle.symm))

theorem printedFixedFibre : printedFixedFibreClaim := by
  intro π hπ
  let L : Labels := fun k => ⟨π k,hπ k⟩
  refine ⟨?_,(printed_fixed_fibre_native L).2⟩
  intro g hg
  exact (printed_fixed_fibre_native L).1 g hg

-- Literal control: the original constant-identity profile, not an
-- arbitrary finite permutation with a supplied cycle count.
private def keyShiftLine : Line := ⟨Equiv.refl F,rfl,rfl⟩
private abbrev keyShiftLabels : Labels :=
  _root_.Order25.RowIncidence.Geometry.Shift.Station keyShiftLine
private abbrev keyShiftActor : Actor := (idle,translation 1)

private theorem keyShift_stable : Stable keyShiftActor keyShiftLabels :=
  (idle_iff _ _).mpr (fun _ => rfl)

private theorem keyShift_holds : stabilizes plain keyShiftActor :=
  (read_stabilizes keyShiftLabels keyShiftActor).mp keyShift_stable

private theorem keyShift_step (i : Slot) : fixedSlotPerm keyShiftActor i = (i.1+1,i.2) := by
  rw [fixedSlotPerm_eq,physicalSlotPermutation_read]
  change (LegendrePairs.Order25.Lines.Orbit.clock (idle,translation 1) i.1,i.2) = _
  rw [clock_add]

private theorem keyShift_power (n : ℕ) (i : Slot) :
    (fixedSlotPerm keyShiftActor ^ n) i = (i.1+(n : F),i.2) := by
  induction n with
  | zero => rw [pow_zero,Equiv.Perm.one_apply,Nat.cast_zero,add_zero]
  | succ n ih =>
      rw [pow_succ',Equiv.Perm.mul_apply,ih,keyShift_step,Nat.cast_succ,add_assoc]

private theorem keyShift_sameCycle (a b : Slot) :
    (fixedSlotPerm keyShiftActor).SameCycle a b ↔ a.2 = b.2 := by
  constructor
  · intro h
    obtain ⟨n,e⟩ := h.exists_nat_pow_eq
    rw [keyShift_power] at e
    have snd := congrArg Prod.snd e
    exact snd
  · intro h
    let n : ℕ := (b.1-a.1).val
    have e : (fixedSlotPerm keyShiftActor ^ n) a = b := by
      rw [keyShift_power]
      apply Prod.ext
      · change a.1 + (((b.1-a.1).val : ℕ) : F) = b.1
        rw [ZMod.natCast_zmod_val, add_comm a.1,sub_add_cancel]
      · exact h
    exact ⟨(n : ℤ),by rw [zpow_natCast]; exact e⟩

private def keyShift_cycles : FixedCycleTag (fixedSlotPerm keyShiftActor) ≃ F where
  toFun := Quotient.lift Prod.snd fun a b h => (keyShift_sameCycle a b).mp h
  invFun s := Quotient.mk _ (0,s)
  left_inv x := Quotient.inductionOn x fun i =>
    Quotient.sound ((keyShift_sameCycle (0,i.2) i).mpr rfl)
  right_inv _ := rfl

private theorem keyShift_cycleCount : Nat.card (FixedCycleTag (fixedSlotPerm keyShiftActor)) = 5 :=
  (Nat.card_congr keyShift_cycles).trans (Nat.card_eq_fintype_card.trans (ZMod.card 5))

private theorem keyShift_mass : mass keyShiftActor keyShiftLabels = 125 := by
  have h := at_origin (idle,translation 1) keyShiftLabels
    (Order25.RowIncidence.Geometry.Shift.pull 1)
    (Order25.RowIncidence.Geometry.Shift.preserved keyShiftLine 1) rfl (by
      intro d k s
      rw [clock_add]; rfl)
  rw [h]
  change 5 ^ finrank F ↥(Order25.RowIncidence.Geometry.Shift.Stationary keyShiftLine 1) = _
  rw [Order25.RowIncidence.Geometry.Shift.dimension keyShiftLine 1 one_ne_zero]
  decide

/-- Five cycles of length five give 125 fixed classes. Omitting the rank of the summed strips
would give 3,125. -/
theorem printedFixedFibre_key_shift :
    Nat.card ↥(fixedPages plain (idle,translation 1)) = 125 ∧
    Nat.card (FixedCycleTag (fixedSlotPerm (idle,translation 1))) = 5 ∧
    fixedRawExponent plain (idle,translation 1) = 3 := by
  have hP := (printedFixedFibre plain (fun _ => ⟨rfl,rfl⟩)).1 keyShiftActor keyShift_holds
  have hN := (printed_fixed_fibre_native keyShiftLabels).1 keyShiftActor keyShift_holds
  have he := cycleRank_read keyShiftActor keyShiftLabels
  change fixedCycleExponent plain keyShiftActor = _ at he
  have hm := (physical_cycle_fixed_mass keyShiftActor keyShiftLabels keyShift_stable).2.1
  have hpow : (5 : ℕ) ^ fixedCycleExponent plain keyShiftActor = 125 :=
    (congrArg (fun n : ℕ => 5^n) he).trans (hm.symm.trans keyShift_mass)
  have h3 : fixedCycleExponent plain keyShiftActor = 3 :=
    Nat.pow_right_injective (show 2 ≤ (5 : ℕ) by decide) (hpow.trans (by decide))
  exact ⟨hP.2.2.2.trans hpow,keyShift_cycleCount,hN.2.2.1.trans h3⟩

/-- The assumption-free numerical obstruction at the actual stable key shift. -/
theorem unprojected_fixed_cycle_count_refuted :
    ¬ (Nat.card ↥(fixedPages plain (idle,translation 1)) =
      5 ^ Nat.card (FixedCycleTag (fixedSlotPerm (idle,translation 1)))) := by
  intro h
  rw [printedFixedFibre_key_shift.1,printedFixedFibre_key_shift.2.1] at h
  exact (by decide : (125 : ℕ) ≠ 3125) h

/-- Two distinct actual members of the same constant-profile stabilizer. -/
private theorem plain_stabilizer_has_two : 1 < Nat.card (OriginalStableActors plain) := by
  let a0 : OriginalStableActors plain := ⟨(idle,translation 0),
    (read_stabilizes keyShiftLabels _).mp ((idle_iff _ _).mpr (fun _ => rfl))⟩
  let a1 : OriginalStableActors plain := ⟨keyShiftActor,keyShift_holds⟩
  have different : a0 ≠ a1 := by
    intro eq
    have e := congrArg (fun a : OriginalStableActors plain =>
      LegendrePairs.Order25.Lines.Orbit.clock a.val 0) eq
    change LegendrePairs.Order25.Lines.Orbit.clock (idle,translation 0) 0 =
      LegendrePairs.Order25.Lines.Orbit.clock (idle,translation 1) 0 at e
    have impossible : (0 : F) = 1 := by simpa only [clock_add,zero_add] using e
    exact zero_ne_one impossible
  let pick : Bool → OriginalStableActors plain := fun b => if b then a1 else a0
  have hpick : Function.Injective pick := by
    intro b c h
    cases b <;> cases c
    · rfl
    · exact (different (show a0 = a1 from h)).elim
    · exact (different (show a1 = a0 from h).symm).elim
    · rfl
  have le := Nat.card_le_card_of_injective pick hpick
  rw [show Nat.card Bool = 2 from Nat.card_eq_fintype_card.trans Fintype.card_bool] at le
  exact le

/-- Adding one to the actual numerator fools floor division on this fibre,
but cannot satisfy the exact denominator-cleared statement. -/
theorem floor_only_fixed_fibre_refuted :
    let S := ∑ a : OriginalStableActors plain, (5 : ℕ) ^ fixedRawExponent plain a.val
    let D := Nat.card (OriginalStableActors plain)
    let C := Nat.card (OriginalOrdinaryFibre plain)
    (S + 1) / D = C ∧ S + 1 ≠ D * C := by
  dsimp only
  have h := (printed_burnside keyShiftLabels).1
  change (∑ a : OriginalStableActors plain, (5 : ℕ) ^ fixedRawExponent plain a.val) =
    Nat.card (OriginalStableActors plain) * Nat.card (OriginalOrdinaryFibre plain) at h
  rw [h]
  refine ⟨?_,Nat.succ_ne_self _⟩
  have hD := plain_stabilizer_has_two
  rw [Nat.mul_add_div (lt_trans (by decide : (0 : ℕ) < 1) hD),
    Nat.div_eq_of_lt hD,Nat.add_zero]

end LegendrePairs.Order25.FifthCensus.ProfileData
end
