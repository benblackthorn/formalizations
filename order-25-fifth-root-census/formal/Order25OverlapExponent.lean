module

public import Order25RowFactor
public import Order25LinesPhysical

/-! Restrict the directions of an exponent table with a second translation. -/

public section

namespace Order25.RowIncidence.Physical
open LegendrePairs.Order25.Lines (Axis Chart A Expo)

/-- The row (0,0) at which the row-dependent part of a column shift vanishes. -/
abbrev o : Axis := (0,0)

/-- A nonconstant common multiplier of the projective columns;
the row-dependent part is normalized at the original row o. -/
@[expose]
def Slide (X : Expo) : Prop :=
  ∃ (T : Equiv.Perm Axis) (m b : Axis → F),
    m o = 0 ∧ (∃ i, m i ≠ 0) ∧
      ∀ i j, X i (T j) = X i j + m i + b j

theorem shear (X : Expo) (a b : Axis → F) :
    Slide (fun i j => X i j + a i + b j) ↔ Slide X := by
  constructor
  · rintro ⟨T,m,c,hz,hn,h⟩
    refine ⟨T,m,fun j => c j + b j - b (T j),hz,hn,?_⟩
    intro i j
    dsimp only at h
    calc
      X i (T j) = (X i (T j) + a i + b (T j)) - a i - b (T j) := by ring
      _ = _ := by rw [h i j]; ring
  · rintro ⟨T,m,c,hz,hn,h⟩
    refine ⟨T,m,fun j => c j + b (T j) - b j,hz,hn,?_⟩
    intro i j
    dsimp only
    rw [h i j]
    ring

theorem orientation (B : Chart) :
    Slide (A B) ↔ ColumnShift B.π (fun s k => B.D k s) := by
  constructor
  · rintro ⟨T,m,c,hz,⟨⟨s,z⟩,hn⟩,h⟩
    exact ⟨T,fun s z => m (s,z),fun k y => c (k,y),hz,⟨s,z,hn⟩,
      fun i z k y => h (i,z) (k,y)⟩
  · rintro ⟨T,m,c,hz,⟨s,z,hn⟩,h⟩
    exact ⟨T,fun i => m i.1 i.2,fun j => c j.1 j.2,hz,⟨(s,z),hn⟩,
      fun i j => h i.1 i.2 j.1 j.2⟩

theorem directions (B : Chart) : Slide (A B) ↔ Common B.π :=
  (orientation B).trans (columnShift_iff _ _)

theorem constant (π : Directions) :
    Common π ↔ ∀ k, Geometry.normal (π k) = Geometry.normal (π 0) := by
  rw [← Geometry.constant_iff]
  constructor
  · intro h k
    apply Subtype.ext
    exact h k
  · intro h k
    exact congrArg (fun l : Geometry.Line => l.val) (h k)

end Order25.RowIncidence.Physical
