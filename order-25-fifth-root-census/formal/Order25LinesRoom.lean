module

public import Order25LinesProject
public import Order25LinesActor

/-! Give the direction and offset conditions for a relabelled chart to represent a fixed class.
-/

public section

namespace LegendrePairs.Order25.Lines.Orbit

open Order25.RowIncidence.Geometry (Labels read Q)

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

/-- A normalized five-label profile paired with a phase class in its own quotient. -/
abbrev Room := Σ L : Labels, Q (read L)

/-- Choose a raw offset table whose projection is the specified phase class. -/
noncomputable def liftRaw (L : Labels) (z : Q (read L)) : Raw :=
  Classical.choose (project_onto (read L) z)

theorem liftRaw_spec (L : Labels) (z : Q (read L)) :
    project (read L) (liftRaw L z) = z :=
  Classical.choose_spec (project_onto (read L) z)

/-- Recover the configuration from normalized labels and a representative of the phase class. -/
@[expose]
noncomputable def display (t : Room) : Config := point ⟨read t.1,liftRaw t.1 t.2⟩

/-- Read the normalized labels and the corresponding phase class from a chart. -/
noncomputable def sample (B : Chart) : Room :=
  ⟨palette B.π,project (read (palette B.π)) B.D⟩

/-- No compatibility between a chosen lift and the original offset
    is assumed. Equality takes place in the actual geometry quotient. -/
theorem display_sample (B : Chart) : display (sample B) = point B := by
  let L := palette B.π
  let z := project (read L) B.D
  exact (config_eq ⟨read L,liftRaw L z⟩ B).mpr ⟨palette_read L,liftRaw_spec L z⟩

theorem display_bijective : Function.Bijective display := by
  constructor
  · rintro ⟨L,x⟩ ⟨M,y⟩ h
    have hh := (config_eq ⟨read L,liftRaw L x⟩ ⟨read M,liftRaw M y⟩).mp h
    have hl : L=M :=
      (palette_read L).symm.trans (hh.1.trans (palette_read M))
    subst M
    have hx : project (read L) (liftRaw L x) = project (read L) (liftRaw L y) := hh.2
    rw [liftRaw_spec,liftRaw_spec] at hx
    rw [hx]
  · intro x
    obtain ⟨B,rfl⟩ := point_onto x
    exact ⟨sample B,display_sample B⟩

/-- Normalized labels and a phase class give unique coordinates on chart configurations. -/
@[expose]
noncomputable def configEquiv : Room ≃ Config :=
  Equiv.ofBijective display display_bijective

/-- Pull back the raw offset table by the affine fibre map and common row permutation. -/
@[expose]
def moveRaw (g : Gamma) (X : Raw) : Raw := fun k s => X (clock g k) (g.1 s)

theorem pulled_offset (g : Gamma) (X : Raw) (k s : F) :
    (pack (moveRaw g X) k).val s =
      (pack X (clock g k)).val (g.1 s) - (pack X (clock g k)).val (g.1 0) := by
  change X (clock g k) (g.1 s) - X (clock g k) (g.1 0) =
    (X (clock g k) (g.1 s) - X (clock g k) 0) -
      (X (clock g k) (g.1 0) - X (clock g k) 0)
  ring

/-- Both tests are on the same original point. Even if its displayed
    direction is fixed, its offset must pass the second test. -/
theorem fixed_iff (g : Gamma) (B : Chart) :
    act g (point B) = point B ↔ palette B.π = palette (pull g B).π ∧
      project B.π B.D = project B.π (moveRaw g B.D) := by
  rw [act_point,eq_comm]
  exact config_eq B (pull g B)

end LegendrePairs.Order25.Lines.Orbit
