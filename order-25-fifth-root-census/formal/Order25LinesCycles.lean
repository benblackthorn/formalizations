module

public import Order25LinesBelts

/-! Parametrize sections along the cycles of multiplication by −1, 2 or 3 on fibre labels. -/

public section

namespace LegendrePairs.Order25.Lines.Orbit.Tame
open LegendrePairs.Order25.Lines renaming residues → labels5

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open scoped Classical

variable {A : Type}

/-- Read five specified values in residue order starting at zero. -/
@[expose]
def cells (a b c d e : A) (k : F) : A :=
  if k=0 then a else if k=1 then b else if k=2 then c
  else if k=3 then d else e

theorem cells_ext {x y : F → A} (h0 : x 0 = y 0) (h1 : x 1 = y 1)
    (h2 : x 2 = y 2) (h3 : x 3 = y 3) (h4 : x 4 = y 4) : x = y := by
  funext s
  rcases labels5 s with rfl|rfl|rfl|rfl|rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

/-- A section satisfying the recurrence along multiplication of fibre labels by q. -/
abbrev Stride (q : F) (f : F → A → A) := Belt (fun k => q*k) f
/-- The possible values at k after the two successive maps through −k and back. -/
abbrev PairAt (f : F → A → A) (k : F) := FixedBy (fun x => f k (f (-k) x))

/-- For negation the section is determined by the fixed site zero and the two opposite pairs. -/
def pairsRead (f : F → A → A) :
    Stride (-1) f ≃ FixedBy (f 0) × PairAt f 1 × PairAt f 2 where
  toFun x :=
    (⟨x.val 0,x.property 0⟩,
     ⟨x.val 1,(congrArg (f 1) (x.property 4)).trans (x.property 1)⟩,
     ⟨x.val 2,(congrArg (f 2) (x.property 3)).trans (x.property 2)⟩)
  invFun y :=
    ⟨cells y.1.val y.2.1.val y.2.2.val (f 3 y.2.2.val) (f 4 y.2.1.val),by
      intro k
      rcases labels5 k with rfl|rfl|rfl|rfl|rfl
      · exact y.1.property
      · exact y.2.1.property
      · exact y.2.2.property
      · rfl
      · rfl⟩
  left_inv x := Subtype.ext (cells_ext rfl rfl rfl (x.property 3) (x.property 4))
  right_inv _ := rfl

/-- For doubling with trivial return, one fixed value at zero and one free value suffice. -/
def twoRead (f : F → A → A)
    (lap : ∀ x, f 1 (f 2 (f 4 (f 3 x))) = x) :
    Stride 2 f ≃ FixedBy (f 0) × A where
  toFun x := (⟨x.val 0,x.property 0⟩,x.val 1)
  invFun y :=
    ⟨cells y.1.val y.2 (f 2 (f 4 (f 3 y.2))) (f 3 y.2) (f 4 (f 3 y.2)),by
      intro k
      rcases labels5 k with rfl|rfl|rfl|rfl|rfl
      · exact y.1.property
      · exact lap _
      · rfl
      · rfl
      · rfl⟩
  left_inv x := by
    have h3 : f 3 (x.val 1) = x.val 3 := x.property 3
    have h4 := (congrArg (f 4) h3).trans (x.property 4)
    have h2 := (congrArg (f 2) h4).trans (x.property 2)
    exact Subtype.ext (cells_ext rfl rfl h2 h3 h4)
  right_inv _ := rfl

/-- For tripling with trivial return, one fixed value at zero and one free value suffice. -/
def threeRead (f : F → A → A)
    (lap : ∀ x, f 1 (f 3 (f 4 (f 2 x))) = x) :
    Stride 3 f ≃ FixedBy (f 0) × A where
  toFun x := (⟨x.val 0,x.property 0⟩,x.val 1)
  invFun y :=
    ⟨cells y.1.val y.2 (f 2 y.2) (f 3 (f 4 (f 2 y.2))) (f 4 (f 2 y.2)),by
      intro k
      rcases labels5 k with rfl|rfl|rfl|rfl|rfl
      · exact y.1.property
      · exact lap _
      · rfl
      · rfl
      · rfl⟩
  left_inv x := by
    have h2 : f 2 (x.val 1) = x.val 2 := x.property 2
    have h4 := (congrArg (f 4) h2).trans (x.property 4)
    have h3 := (congrArg (f 3) h4).trans (x.property 3)
    exact Subtype.ext (cells_ext rfl rfl h2 h3 h4)
  right_inv _ := rfl

end LegendrePairs.Order25.Lines.Orbit.Tame
