module

public import Order25OrbitAffineDirection
import Mathlib.Data.Fintype.EquivFin

public section

/- The phase height selects one representative of each five-cycle. Fintype.equivOfCardEq labels
those five representatives. -/
namespace LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale.Affine
namespace Direction
variable {A : Table} (d : Direction A)

/-- Rows of height zero, one from each orbit of the chosen translation. -/
abbrev Layer := {i : Site // d.height i=0}

/-- Translate a row back by its height to find the representative of its orbit. -/
noncomputable def baseOf (i : Site) : d.Layer :=
  ⟨d.jump i (-d.height i),by rw [d.height_jump,add_neg_cancel]⟩

theorem restore (i : Site) : d.jump (d.baseOf i).val (d.height i) = i := by
  change d.jump (d.jump i (-d.height i)) (d.height i) = i
  rw [d.jump_add,neg_add_cancel,d.jump_zero]

theorem labels (a : d.Layer) (u : Five) :
    d.baseOf (d.jump a.val u)=a ∧ d.height (d.jump a.val u)=u := by
  have hu : d.height (d.jump a.val u)=u := by rw [d.height_jump,a.property,zero_add]
  refine ⟨Subtype.ext ?_,hu⟩
  change d.jump (d.jump a.val u) (-d.height (d.jump a.val u)) = a.val
  rw [hu,d.jump_add,add_neg_cancel,d.jump_zero]

/-- Recover a row from the representative of its orbit and its height in the orbit. -/
noncomputable def cycles : d.Layer × Five ≃ Site where
  toFun x := d.jump x.1.val x.2
  invFun i := (d.baseOf i,d.height i)
  left_inv x := Prod.ext (d.labels x.1 x.2).1 (d.labels x.1 x.2).2
  right_inv i := d.restore i

theorem five_bases : Fintype.card d.Layer = Fintype.card Five := by
  have prod := Fintype.card_congr d.cycles
  have f : Fintype.card Five = 5 := by simp [Five,ZMod.card]
  have a : Fintype.card Site = 25 := by simp [Site,Five,ZMod.card]
  rw [Fintype.card_prod,f,a] at prod
  rw [f]
  omega

/-- Label the five rows of height zero by the elements of the field. -/
noncomputable def name : Five ≃ d.Layer := Fintype.equivOfCardEq d.five_bases.symm

/-- Order the rows by their orbit label and their height along the translation direction. -/
noncomputable def index : Equiv.Perm Site where
  toFun x := d.jump (d.name x.1).val x.2
  invFun i := (d.name.symm (d.baseOf i),d.height i)
  left_inv x := by
    have p := d.labels (d.name x.1) x.2
    exact Prod.ext ((congrArg d.name.symm p.1).trans (d.name.symm_apply_apply x.1)) p.2
  right_inv i := by
    change d.jump (d.name (d.name.symm (d.baseOf i))).val (d.height i) = i
    rw [Equiv.apply_symm_apply,d.restore]

theorem labelled (s u : Five) (j : Site) :
    based A (d.index (s,u)) j = based A (d.index (s,0)) j + u*d.P j := by
  change based A (d.jump (d.name s).val u) j =
    based A (d.jump (d.name s).val 0) j + u*d.P j
  rw [d.jump_zero,d.travel]

end Direction
end LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale.Affine
