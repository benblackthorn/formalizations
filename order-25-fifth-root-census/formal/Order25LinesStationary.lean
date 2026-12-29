module

public import Order25LinesRoom

/-! Partition the fixed configurations by their direction data. -/

public section

namespace LegendrePairs.Order25.Lines.Orbit

open Order25.RowIncidence.Geometry (Labels read Q)

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

/-- Row and fibre substitution restores the same normalized profile. -/
@[expose]
def Stable (g : Gamma) (L : Labels) : Prop :=
  L = palette (pull g ⟨read L,fun _ _ => 0⟩).π

theorem stable_iff (g : Gamma) (L : Labels) :
    Stable g L ↔ ∀ k : F,
      _root_.Order25.RowIncidence.Geometry.normal
        (g.1.trans (L (clock g k)).val) = L k := by
  constructor
  · exact fun h k => (congrFun (show L =
      palette (pull g ⟨read L,fun _ _ => 0⟩).π from h) k).symm
  · exact fun h => funext (fun k => (h k).symm)

/-- Every representative of the given phase class returns to it after pullback. -/
@[expose]
def Returns (g : Gamma) (L : Labels) (z : Q (read L)) : Prop :=
  ∀ X : Raw, project (read L) X = z → project (read L) (moveRaw g X) = z

theorem display_raw (L : Labels) (X : Raw) :
    configEquiv ⟨L,project (read L) X⟩ = point ⟨read L,X⟩ := by
  let z := project (read L) X
  exact (config_eq ⟨read L,liftRaw L z⟩ ⟨read L,X⟩).mpr ⟨rfl,liftRaw_spec L z⟩

theorem fixed_raw (g : Gamma) (L : Labels) (z : Q (read L)) (X : Raw)
    (hx : project (read L) X = z) :
    act g (configEquiv ⟨L,z⟩) = configEquiv ⟨L,z⟩ ↔
      Stable g L ∧ project (read L) (moveRaw g X) = z := by
  subst z
  rw [display_raw,fixed_iff]
  change palette (read L) = palette (pull g ⟨read L,X⟩).π ∧
    project (read L) X = project (read L) (moveRaw g X) ↔ _
  rw [palette_read]
  exact and_congr Iff.rfl eq_comm

/-- The second test is simultaneous over all representatives of z.
    The backwards direction needs one actual lift; project_onto supplies it. -/
theorem fixed_room (g : Gamma) (t : Room) :
    act g (configEquiv t) = configEquiv t ↔ Stable g t.1 ∧ Returns g t.1 t.2 := by
  rcases t with ⟨L,z⟩
  obtain ⟨X,hx⟩ := project_onto (read L) z
  constructor
  · intro h
    refine ⟨((fixed_raw g L z X hx).mp h).1,?_⟩
    exact fun Y hy => ((fixed_raw g L z Y hy).mp h).2
  · rintro ⟨h,k⟩
    exact (fixed_raw g L z X hx).mpr ⟨h,k X hx⟩

/-- For each profile collect its phase classes with both profile and class fixed by g. -/
abbrev Live (g : Gamma) :=
  Σ L : Labels, {z : Q (read L) // Stable g L ∧ Returns g L z}

/-- Pairs of normalized labels and phase class that the substitution preserves. -/
abbrev Seen (g : Gamma) := {t : Room // Stable g t.1 ∧ Returns g t.1 t.2}
/-- Configurations modulo gauge and output alignment that the substitution g fixes. -/
abbrev Hits (g : Gamma) := {x : Config // act g x = x}

/-- Separate the profile index from the two conditions for a fixed configuration. -/
def partition (g : Gamma) : Live g ≃ Seen g where
  toFun t := ⟨⟨t.1,t.2.val⟩,t.2.property⟩
  invFun t := ⟨t.val.1,⟨t.val.2,t.property⟩⟩
  left_inv := by rintro ⟨L,⟨z,h⟩⟩; rfl
  right_inv := by rintro ⟨⟨L,z⟩,h⟩; rfl

/-- Identify fixed profile and phase pairs with the configurations fixed by g. -/
noncomputable def selected (g : Gamma) : Seen g ≃ Hits g where
  toFun t := ⟨configEquiv t.val,(fixed_room g t.val).mpr t.property⟩
  invFun x := ⟨configEquiv.symm x.val,(fixed_room g (configEquiv.symm x.val)).mp (by
    rw [configEquiv.apply_symm_apply]
    exact x.property)⟩
  left_inv t := Subtype.ext (configEquiv.symm_apply_apply t.val)
  right_inv x := Subtype.ext (configEquiv.apply_symm_apply x.val)

/-- Index all fixed configurations by profiles and the phase classes that return to themselves. -/
noncomputable def stationaryEquiv (g : Gamma) : Live g ≃ Hits g :=
  (partition g).trans (selected g)

end LegendrePairs.Order25.Lines.Orbit
