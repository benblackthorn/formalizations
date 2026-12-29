module

public import Order25UnionCode
public import Mathlib.SetTheory.Cardinal.Finite

/-! Define the translation subfamilies and ordinary equivalence enlarged by transposition. -/

public section

noncomputable section
namespace Order25.RowIncidence.Physical
open LegendrePairs.Order25.Lines (Square Butson RowArm PhysicalOrd)
open LegendrePairs.Order25.Lines.Orbit (Deck Classes tag tag_eq)

/-- An explicit classification criterion on every pair of inputs.
The image is required to be onto; unused labels do not count. -/
@[expose]
def Counted {X : Type} (R : Square → Square → Prop) (read : X → Square) (n : ℕ) : Prop :=
  ∃ (C : Type) (f : X → C), Function.Surjective f ∧
    (∀ x y, f x = f y ↔ R (read x) (read y)) ∧ Nat.card C = n

theorem restrict_count {X C : Type} {n : ℕ} (read : X → Square)
    (f : X → C) (onto_f : Function.Surjective f)
    (exact_f : ∀ x y, f x = f y ↔ PhysicalOrd (read x) (read y))
    (P : X → Prop) (Q : C → Prop) (agree : ∀ x, P x ↔ Q (f x))
    (amount : Nat.card {c : C // Q c} = n) :
    Counted PhysicalOrd (fun x : {x : X // P x} => read x.val) n := by
  refine ⟨{c : C // Q c},fun x => ⟨f x.val,(agree x.val).mp x.property⟩,?_,?_,amount⟩
  · intro c
    obtain ⟨x,e⟩ := onto_f c.val
    have p : P x := by
      apply (agree x).mpr
      rw [e]
      exact c.property
    exact ⟨⟨x,p⟩,Subtype.ext e⟩
  · intro x y
    exact ⟨fun e => (exact_f x.val y.val).mp (congrArg Subtype.val e),
      fun e => Subtype.ext ((exact_f x.val y.val).mpr e)⟩

/-- Butson matrices whose transposes admit a nontrivial row translation. -/
abbrev ColumnDeck := {H : Square // Butson H ∧ RowArm (flip H)}
/-- Members of the row family with no nontrivial column translation. -/
abbrev OnlyDeck := {H : Deck // ¬ RowArm (flip H.val)}
/-- Members of the row family also admitting a nontrivial column translation. -/
abbrev DoubleDeck := {H : Deck // RowArm (flip H.val)}
/-- Matrices in the union ordinarily equivalent to their transposes. -/
abbrev FixedDeck := {H : UnionDeck // PhysicalOrd (flip H.val) H.val}

/-- Transpose a matrix with a column translation to obtain one with a row translation. -/
def asRow (G : ColumnDeck) : Deck :=
  ⟨flip G.val,butson_flip G.property.1,G.property.2⟩

/-- Use the ordinary row class of the transpose to label a matrix in the column family. -/
def colTag (G : ColumnDeck) : Classes := tag (asRow G)

theorem col_onto : Function.Surjective colTag := by
  intro c
  obtain ⟨H,rfl⟩ := represented c
  exact ⟨⟨flip H.val,butson_flip H.property.1,H.property.2⟩,rfl⟩

theorem col_eq (G J : ColumnDeck) :
    colTag G = colTag J ↔ PhysicalOrd G.val J.val :=
  ⟨fun e => ordinary_flip ((tag_eq (asRow G) (asRow J)).mp e),
   fun e => (tag_eq (asRow G) (asRow J)).mpr (ordinary_flip e)⟩

/-- Ordinary equivalence with the additional option of transposing the first matrix. -/
@[expose]
def Enlarged (H G : Square) : Prop := PhysicalOrd H G ∨ PhysicalOrd (flip H) G

end Order25.RowIncidence.Physical
