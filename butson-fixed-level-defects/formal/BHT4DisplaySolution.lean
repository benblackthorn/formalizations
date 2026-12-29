module

public import BHT4DisplayStatement
public import BHP3LiteralSeed
public import BHT4UnitaryCarrier
public import BHT4TowerProfiles
import BHT4DisplayDigits
import BHP3RectCarrier
import BHC5CurveRowsPhysical
import BHT4TowerConclusion
import BHT4SeedMoments

noncomputable section

namespace BHT4Printed
open Butson.OrderedFive.Display (Key Slot table digit all_cells)
open scoped BigOperators
open BHP3Rect.Transport renaming cell → seedDigit
open BHP3Rect.Numbered (fifthRoot printed_primitive)
open BHT4Block

private theorem digit_read (i j : Slot) : table i j = seedDigit i j := by
  change digit i j = seedDigit i j
  rw [all_cells]
  rcases i with ⟨b,s⟩
  rcases j with ⟨c,t⟩
  cases b <;> cases c <;> revert s t <;> decide

private theorem rect_read (a b : Site) : rect a b = BHP3Rect.rect a b := by
  unfold rect
  rw [digit_read, digit_read, digit_read, digit_read]; rfl

private theorem gen_read (u : Keyˣ) :
    (Physical.gen fifthRoot printed_primitive u).val = B u := by
  apply Matrix.ext
  intro a b
  rw [Physical.gen_val]
  change _ = (10 : ℂ)⁻¹ * fifthRoot ^ ((u : Key) * rect a b).val
  rw [rect_read]

public theorem unitary_realization (u : Keyˣ) : ∃! x : Full, x.val = B u := by
  refine ⟨Physical.gen fifthRoot printed_primitive u, gen_read u, ?_⟩
  intro x hx
  exact Subtype.ext (hx.trans (gen_read u).symm)

private theorem letter_iff (x : Full) (u : Keyˣ) :
    x.val = B u ↔ x = Physical.gen fifthRoot printed_primitive u := by
  constructor
  · intro hx
    obtain ⟨w, _, unique⟩ := unitary_realization u
    exact (unique x hx).trans (unique _ (gen_read u)).symm
  · rintro rfl
    exact gen_read u

private theorem cyclic_read :
    cyclicLetters = ({Physical.gen fifthRoot printed_primitive 1} : Set Full) := by
  apply Set.ext
  intro x
  exact letter_iff x 1

private theorem joint_read :
    jointLetters = Set.range (Physical.gen fifthRoot printed_primitive) := by
  apply Set.ext
  intro x
  constructor
  · rintro ⟨u, h⟩
    exact ⟨u, ((letter_iff x u).mp h).symm⟩
  · rintro ⟨u, h⟩
    exact ⟨u, (letter_iff x u).mpr h.symm⟩

private theorem direction_read (H : Subgroup Full) (V : Space) :
    direction H V ↔ Physical.direction H V := Iff.rfl

private theorem axes_read (H : Subgroup Full) :
    Submodule.span ℝ {V : Space | direction H V} = Physical.axes H := by
  change _ = Submodule.span ℝ {V : Space | Physical.direction H V}
  apply congrArg (Submodule.span ℝ)
  exact Set.ext (fun V => direction_read H V)

private theorem dimension_read (H : Subgroup Full) :
    dimension H = Physical.dimension H :=
  congrArg (fun W : Submodule ℝ Space => Module.finrank ℝ ↥W) (axes_read H)

public theorem c_read :
    dimension C = Physical.dimension (Physical.C fifthRoot printed_primitive) := by
  rw [dimension_read]
  unfold C
  rw [cyclic_read]; rfl

public theorem g_read :
    dimension G = Physical.dimension (Physical.G fifthRoot printed_primitive) := by
  rw [dimension_read]
  unfold G
  rw [joint_read]; rfl

public theorem physical_power (r : ℕ) :
    power r = Tower.matrix fifthRoot printed_primitive r := by
  apply Matrix.ext
  intro i j
  change (∏ t : Fin r, fifthRoot ^ (table (i t) (j t)).val) =
    ∏ t : Fin r, BHP3Rect.Level.seed fifthRoot printed_primitive (i t) (j t)
  rw [BHP3Rect.Numbered.read_seed]
  refine Finset.prod_congr rfl ?_
  intro t _
  rw [digit_read]; rfl

public theorem all_marks (α : ∀ r : ℕ, Word r) : statementAt α := by
  obtain ⟨hc,hg⟩ :=
    Butson.SheetMeasure.LocalVolume.Hilbert.signed_seeds fifthRoot printed_primitive
  have hc' : Tower.SignedMoment (Physical.C fifthRoot printed_primitive) := hc
  have hg' : Tower.SignedMoment (Physical.G fifthRoot printed_primitive) := hg
  obtain ⟨positive,every⟩ := Tower.from_signed fifthRoot printed_primitive hc' hg'
  have real : realAt α = (fun r =>
      ((BHP3Rect.Numbered.defects (Tower.matrix fifthRoot printed_primitive r) (α r)).1 : ℝ)) := by
    funext r
    unfold realAt
    rw [physical_power, Butson.SheetMeasure.CurveRows.defects_eq]
  have rat : rationalAt α = (fun r =>
      ((BHP3Rect.Numbered.defects (Tower.matrix fifthRoot printed_primitive r) (α r)).2 : ℝ)) := by
    funext r
    unfold rationalAt
    rw [physical_power, Butson.SheetMeasure.CurveRows.defects_eq]
  have rates : Tower.Rates (dimension C) (dimension G) (realAt α) (rationalAt α) := by
    rw [c_read,g_read,real,rat]
    exact every α
  obtain ⟨A,B,a,b,x,y,_⟩ := rates.leading
  refine ⟨rates.printed,⟨A,B,a,b,x,y⟩,rates.share,rates.gap,?_⟩
  intro r hr
  obtain ⟨card,bh,least⟩ := positive r hr
  refine ⟨card,?_⟩
  unfold levelFive
  rw [physical_power]
  refine ⟨bh.1,bh.2.1,bh.2.2,?_⟩
  rw [Butson.SheetMeasure.CurveRows.attainable_eq]
  exact least

public theorem solution : statement := all_marks first

end BHT4Printed
