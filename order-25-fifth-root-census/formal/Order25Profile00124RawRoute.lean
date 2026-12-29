module

public import Order25Profile00001FlatReader
public import Order25Profile00001Ordinary
public import Order25ProfileRawMatrix
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Field.ZMod

/-! Compute the ordinary count for 00124 by elimination for the identity substitution. -/

public section
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.Roster

open ProfileData (Actor aligned pull key)
open Order25.RowIncidence.Geometry.CountAct.Physical (matrixAt mass_matrixAt)
open LegendrePairs.Order25.Lines.Orbit (Gamma Stable palette mass)
open LegendrePairs.Order25.Lines.Orbit.Pointed (Stabilizer OrdinaryFibre local_average_indexed)
open Order25.RowIncidence.Schur (rank_of_checked)
open scoped BigOperators

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

/-- Original row index 7, preserving the literal 00124 word and original identity. -/
@[expose] def id00124 : Actor := (Equiv.refl F, ⟨1,one_ne_zero⟩, 0)

/-- The combined matrix for the identity, the only stabilizer element of profile 00124. -/
@[expose] def raw00124 : Matrix (Fin 25) (Fin 45) F :=
  matrixAt (printedProfile 7) id00124.1 id00124.2.1.val id00124.2.2

/-- The eighteen pivot positions and inverses for the identity on profile 00124. -/
@[expose] def pivots00124 : List (Fin 25 × Fin 45 × F) :=
  [(0,0,1),(1,1,1),(2,2,1),(3,3,1),(4,4,1),(5,5,4),(6,10,4),(7,11,4),
   (8,12,4),(9,13,4),(10,6,4),(11,15,1),(13,17,1),(15,7,4),(16,16,1),
   (17,18,1),(20,8,4),(21,19,1)]

/-- Check the ordered pivots and successive Schur matrices against the 25 × 45 matrix for the
identity on 00124. -/
structure Checked00124 where
  /-- The successive pivots and residual matrices for the identity substitution on 00124. -/
  stages : List FlatStep
  ordered : stages.map FlatStep.pivot = pivots00124
  transitions : FlatChecked raw00124 stages

theorem Checked00124.rank (c : Checked00124) : raw00124.rank = 18 := by
  have hr := rank_of_checked _ _ (flat_sound _ _ c.transitions)
  have hp := congrArg List.length c.ordered
  rw [List.length_map] at hr hp
  exact hr.trans (hp.trans (by decide : pivots00124.length = 18))

private theorem idAligned :
    aligned (pull id00124 (printedProfile 7)) (printedProfile 7) := by
  refine ⟨fun _ => 1,fun _ => 0,fun _ => one_ne_zero,?_⟩
  intro k s
  simp [pull,id00124,key]

private theorem only_id_checked :
    ∀ r ∈ permsOfFinset (Finset.univ : Finset F),
      ∀ (a : {u : F // u ≠ 0}) (b : F),
      computedPull (r,a,b) (printedInput 7) = printedInput 7 →
        (r,a,b) = id00124 := by decide +kernel

theorem singletonStable00124 (g : Stabilizer (palette (printedProfile 7))) :
    g.val = id00124 := by
  rcases g with ⟨⟨r,a,b⟩,h⟩
  have hr : r ∈ permsOfFinset (Finset.univ : Finset F) := by
    simp [mem_perms_of_finset_iff]
  exact only_id_checked r hr a b ((printedStable_iff 7 _).mp h)

private def idle00124 : Stabilizer (palette (printedProfile 7)) :=
  ⟨id00124,(printedStable_align 7 id00124).mpr idAligned⟩

/-- Index the stabilizer of profile 00124 by its single element, the identity. -/
def physicalIndex00124 : Stabilizer (palette (printedProfile 7)) ≃ Fin 1 where
  toFun _ := 0
  invFun _ := idle00124
  left_inv g := Subtype.ext (singletonStable00124 g).symm
  right_inv i := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt)).symm

theorem ordinary00124_by_checked_raw (cert : Checked00124) :
    Nat.card (OrdinaryFibre (printedProfile 7)) = 78125 := by
  have hm : mass idle00124.val (palette (printedProfile 7)) = 78125 := by
    rw [mass_matrixAt _ _ idle00124.property,read_printed_palette]
    change (5:ℕ)^(25-raw00124.rank)=78125
    rw [cert.rank]; decide
  have eq := local_average_indexed (palette (printedProfile 7)) physicalIndex00124
  change (∑ _ : Fin 1, mass idle00124.val (palette (printedProfile 7))) =
    1 * Nat.card (OrdinaryFibre (_root_.Order25.RowIncidence.Geometry.read
        (palette (printedProfile 7)))) at eq
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_nsmul,
    hm, one_mul, read_printed_palette] using eq.symm

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.Roster
end
