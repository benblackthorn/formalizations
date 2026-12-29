module

public import Order25UnionTranspose
public import Order25OverlapClasses
import Order25UnionTransport

/-! Encode an ordinary class in the union using the row side first. -/

public section

noncomputable section
namespace Order25.RowIncidence.Physical
open LegendrePairs.Order25.Lines (Square Butson RowArm PhysicalOrd)
open LegendrePairs.Order25.Lines.Orbit (Deck Classes tag tag_eq)
open scoped Classical

/-- Butson matrices with a nontrivial projective translation on at least one axis. -/
abbrev UnionDeck := {H : Square // Butson H ∧ (RowArm H ∨ RowArm (flip H))}
/-- Ordinary classes with a row translation and no nontrivial column translation. -/
abbrev Lone := {c : Classes // ¬ Both c}
/-- Index the union by all row classes together with transposes of the row-only classes. -/
abbrev OrdCode := Classes ⊕ Lone

theorem represented (c : Classes) : ∃ H : Deck, tag H = c := by
  refine Quotient.inductionOn c ?_
  intro H
  exact ⟨H,rfl⟩

/-- Include a matrix from the row family in the union by retaining its row translation. -/
@[expose]
def embed (H : Deck) : UnionDeck :=
  ⟨H.val,H.property.1,Or.inl H.property.2⟩

/-- Transpose a matrix and exchange the two translation conditions. -/
@[expose]
def turn (H : UnionDeck) : UnionDeck :=
  ⟨flip H.val,butson_flip H.property.1,H.property.2.elim Or.inr Or.inl⟩

theorem turn_turn (H : UnionDeck) : turn (turn H) = H := by
  apply Subtype.ext
  rfl

/-- Regard a member of the union with a row translation as a member of the row family. -/
def front (H : UnionDeck) (h : RowArm H.val) : Deck :=
  ⟨H.val,H.property.1,h⟩

/-- Transpose a matrix lacking a row translation to obtain a member of the row family. -/
def back (H : UnionDeck) (h : ¬ RowArm H.val) : Deck :=
  ⟨flip H.val,butson_flip H.property.1,H.property.2.resolve_left h⟩

/-- Assign a column-only matrix the row-only class of its transpose. -/
def tail (H : UnionDeck) (h : ¬ RowArm H.val) : Lone :=
  ⟨tag (back H h),fun e => h ((both_tag (back H h)).mp e)⟩

/-- Row arm first. The right summand consists of column-only matrices
read through their transposes; no second copy of the overlap is present. -/
def code (H : UnionDeck) : OrdCode :=
  if h : RowArm H.val then Sum.inl (tag (front H h)) else Sum.inr (tail H h)

theorem code_embed (H : Deck) : code (embed H) = Sum.inl (tag H) := by
  have h : RowArm (embed H).val := H.property.2
  rw [code,dite_eq_left h]; rfl

theorem exhibit (c : Lone) {H : Deck} (e : tag H = c.val) :
    code (turn (embed H)) = Sum.inr c := by
  have h : ¬ RowArm (turn (embed H)).val := by
    intro h₀
    apply c.property
    rw [← e]
    exact (both_tag H).mpr h₀
  rw [code,dite_eq_right h]
  apply congrArg Sum.inr
  apply Subtype.ext
  exact e

theorem onto : Function.Surjective code := by
  rintro (c | c)
  · obtain ⟨H,rfl⟩ := represented c
    exact ⟨embed H,code_embed H⟩
  · obtain ⟨H,e⟩ := represented c.val
    exact ⟨turn (embed H),exhibit c e⟩

theorem code_eq (H G : UnionDeck) :
    code H = code G ↔ PhysicalOrd H.val G.val := by
  by_cases h : RowArm H.val <;> by_cases g : RowArm G.val
  · rw [code,code,dite_eq_left h,dite_eq_left g]
    exact ⟨fun e => (tag_eq (front H h) (front G g)).mp (Sum.inl.inj e),
      fun e => congrArg Sum.inl ((tag_eq (front H h) (front G g)).mpr e)⟩
  · rw [code,code,dite_eq_left h,dite_eq_right g]
    exact ⟨(fun e => by cases e),fun e => (g ((arm_iff e).mp h)).elim⟩
  · rw [code,code,dite_eq_right h,dite_eq_left g]
    exact ⟨(fun e => by cases e),fun e => (h ((arm_iff e).mpr g)).elim⟩
  · rw [code,code,dite_eq_right h,dite_eq_right g]
    constructor
    · intro e
      have t : tag (back H h) = tag (back G g) := congrArg Subtype.val (Sum.inr.inj e)
      exact ordinary_flip ((tag_eq (back H h) (back G g)).mp t)
    · intro e
      apply congrArg Sum.inr
      apply Subtype.ext
      exact (tag_eq (back H h) (back G g)).mpr (ordinary_flip e)

end Order25.RowIncidence.Physical
