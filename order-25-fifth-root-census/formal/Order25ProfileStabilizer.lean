module

import Order25LinesConjugate

public import Order25ProfileFixedCokernel
public import Order25LinesRegular
public import Order25LinesClasses
import Mathlib.Logic.Equiv.Basic

/-! Identify ordinary classes in a profile fibre with stabilizer orbits on phases. -/

public section
noncomputable section
namespace LegendrePairs.Order25.Lines.Orbit.Pointed
open LegendrePairs.Order25.Lines.Orbit renaming acted → regular_act

open Order25.RowIncidence.Geometry (Labels read)
open Order25.RowIncidence.Geometry.Offsets (Space)
open Order25.RowIncidence.Geometry.CountAct (fixedDescend fixedDescend_pack)

/-- Row and fibre substitutions that leave the normalized labels unchanged. -/
abbrev Stabilizer (L : Labels) := {g : Gamma // Stable g L}

/-- The original Config point in the fibre over exactly L. -/
def here (L : Labels) (x : Space L) : Config := configEquiv ⟨L,x⟩

theorem here_injective (L : Labels) : Function.Injective (here L) := by
  intro x y h
  obtain ⟨X,hX⟩ := project_onto (read L) x
  obtain ⟨Y,hY⟩ := project_onto (read L) y
  have a : here L x = point ⟨read L,X⟩ := by
    rw [← hX]
    exact display_raw L X
  have b : here L y = point ⟨read L,Y⟩ := by
    rw [← hY]
    exact display_raw L Y
  rw [a,b] at h
  exact hX.symm.trans (((config_eq ⟨read L,X⟩ ⟨read L,Y⟩).mp h).2.trans hY)

/-- To go between two points in the same fibre an actor must fix the label
and send this very offset to the target. Only the source offset is supplied. -/
theorem here_iff (g : Gamma) (L : Labels) (x y : Space L) (X : Raw)
    (hx : project (read L) X = x) :
    act g (here L x) = here L y ↔
      Stable g L ∧ project (read L) (moveRaw g X) = y := by
  obtain ⟨Y,hy⟩ := project_onto (read L) y
  have a : here L x = point ⟨read L,X⟩ := by
    rw [← hx]
    exact display_raw L X
  have b : here L y = point ⟨read L,Y⟩ := by
    rw [← hy]
    exact display_raw L Y
  rw [a,b,act_point]
  refine eq_comm.trans ?_
  rw [config_eq,palette_read]
  change Stable g L ∧ project (read L) Y = project (read L) (moveRaw g X) ↔ _
  rw [hy]
  exact and_congr Iff.rfl eq_comm

/-- Pullback on the actual phase quotient, not an auxiliary permutation of labels. -/
def step (L : Labels) (a : Stabilizer L) (x : Space L) : Space L :=
  fixedDescend a.val L a.property x

theorem here_step (L : Labels) (a : Stabilizer L) (x : Space L) :
    act a.val (here L x) = here L (step L a x) := by
  obtain ⟨X,hx⟩ := project_onto (read L) x
  apply (here_iff a.val L x _ X hx).mpr
  refine ⟨a.property,?_⟩
  rw [← hx]
  exact (fixedDescend_pack a.val L a.property X).symm

theorem here_stable (g : Gamma) (L : Labels) (x : Space L) :
    Stable g L ↔ ∃ y : Space L, act g (here L x) = here L y := by
  constructor
  · intro hg
    exact ⟨step L ⟨g,hg⟩ x,here_step L ⟨g,hg⟩ x⟩
  · rintro ⟨y,hy⟩
    obtain ⟨X,hx⟩ := project_onto (read L) x
    exact ((here_iff g L x y X hx).mp hy).1

private theorem regular_stable (L : Labels) (a : Stabilizer L) (g : Gamma) :
    Stable g L ↔ Stable (regular a.val g) L := by
  rw [here_stable g L (step L a 0),here_stable (regular a.val g) L 0]
  simp only [regular_act,here_step L a 0]

/-- Left multiplication restricts to a permutation of the original stabilizer.
The statement about step is in right-action order. -/
theorem step_right (L : Labels) (a : Stabilizer L) :
    ∃ e : Equiv.Perm (Stabilizer L), ∀ b x, step L (e b) x = step L b (step L a x) := by
  let e : Equiv.Perm (Stabilizer L) := (regular a.val).subtypeEquiv (regular_stable L a)
  refine ⟨e,?_⟩
  intro b x
  apply here_injective L
  rw [← here_step L (e b),← here_step L b,← here_step L a]
  exact regular_act a.val b.val (here L x)

/-- The ordinary matrix classes represented by phases over one fixed normalized profile. -/
abbrev ClassImage (L : Labels) := Set.range (fun x : Space L => q (here L x))

/-- Assign the class of a phase to the image of its profile in the census. -/
def code (L : Labels) (x : Space L) : ClassImage L :=
  ⟨q (here L x),x,rfl⟩

theorem code_project (L : Labels) (X : Raw) :
    (code L (project (read L) X)).val = q (point ⟨read L,X⟩) :=
  congrArg q (display_raw L X)

theorem code_onto (L : Labels) : Function.Surjective (code L) := by
  rintro ⟨c,⟨x,rfl⟩⟩
  exact ⟨x,rfl⟩

theorem code_same (L : Labels) (x y : Space L) :
    code L x = code L y ↔ ∃ a : Stabilizer L, step L a x = y := by
  rw [Subtype.ext_iff]
  change q (here L x) = q (here L y) ↔ _
  rw [same]
  constructor
  · rintro ⟨g,hg⟩
    have h := (here_stable g L x).mpr ⟨y,hg⟩
    exact ⟨⟨g,h⟩,here_injective L ((here_step L ⟨g,h⟩ x).symm.trans hg)⟩
  · rintro ⟨a,ha⟩
    exact ⟨a.val,(here_step L a x).trans (congrArg (here L) ha)⟩

theorem step_fixed_iff (L : Labels) (a : Stabilizer L) (x : Space L) :
    step L a x = x ↔ Returns a.val L x := by
  constructor
  · intro h
    have e := (here_step L a x).trans (congrArg (here L) h)
    exact ((fixed_room a.val ⟨L,x⟩).mp e).2
  · intro h
    apply here_injective L
    exact (here_step L a x).symm.trans ((fixed_room a.val ⟨L,x⟩).mpr ⟨a.property,h⟩)

end LegendrePairs.Order25.Lines.Orbit.Pointed
end
