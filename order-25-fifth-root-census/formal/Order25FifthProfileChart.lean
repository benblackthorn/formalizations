module

public import Order25FifthProfileStatement
public import Order25LinesEntries
import Order25LinesMoves

public section

/- Identification on the literal ordered rows,
   not by matching numbers or an unverified actor choice. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.ProfileData

open scoped Classical
open LegendrePairs.Order25.Lines (Chart Decodes A tone Ordinary)
open LegendrePairs.Order25.Lines.Orbit (ordinary_id ordinary_comp)

/-- Read the phase with the fibre argument first for the chart convention. -/
@[expose]
def raw (D : Offsets) (k s : F) : F := D s k
/-- Pair the fibre permutations with their offsets in fibre-first order. -/
@[expose]
def chart (π : Directions) (D : Offsets) : Chart := ⟨π,raw D⟩

theorem panel_table (π : Directions) (D : Offsets) :
    panel π D = LegendrePairs.Order25.Lines.table (A (chart π D)) := by
  funext i j
  change tone (i.2*j.1 + π j.1 i.1*j.2 + D i.1 j.1) =
    tone (i.2*j.1 + D i.1 j.1 + j.2*π j.1 i.1)
  exact congrArg tone (by ring)

theorem ordered (π : Directions) (D : Offsets) :
    Decodes (panel π D) (chart π D) := by
  rw [panel_table]
  refine ⟨Equiv.refl _,Equiv.refl _,fun _ => 0,fun _ => 0,?_⟩
  intro i j
  change tone (A (chart π D) i j) = tone (A (chart π D) i j + 0 + 0)
  rw [add_zero,add_zero]

theorem classes (π σ : Directions) (D E : Offsets) :
    ordinary (panel π D) (panel σ E) ↔ Ordinary (chart π D) (chart σ E) := by
  rw [panel_table,panel_table]
  unfold ordinary Ordinary
  apply exists_congr
  intro R
  apply exists_congr
  intro S
  exact LegendrePairs.Order25.Lines.fixed_entries (chart π D) (chart σ E) R S

theorem self (π : Directions) (D : Offsets) : ordinary (panel π D) (panel π D) :=
  (classes _ _ _ _).mpr (ordinary_id _)

theorem reverse {π σ : Directions} {D E : Offsets}
    (e : ordinary (panel π D) (panel σ E)) : ordinary (panel σ E) (panel π D) :=
  (classes σ π E D).mpr
    (LegendrePairs.Order25.Lines.Ordinary.back ((classes π σ D E).mp e))

theorem compose {π σ τ : Directions} {D E T : Offsets}
    (e : ordinary (panel π D) (panel σ E))
    (f : ordinary (panel σ E) (panel τ T)) : ordinary (panel π D) (panel τ T) :=
  (classes _ _ _ _).mpr
    (ordinary_comp ((classes _ _ _ _).mp e) ((classes _ _ _ _).mp f))

end LegendrePairs.Order25.FifthCensus.ProfileData
end
