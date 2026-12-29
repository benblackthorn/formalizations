module

public import Cyc22Shared93Window

public section

open scoped BigOperators

namespace Cyc22.Shared93.Dual

open Jet
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- Selection of the first or second frequency layer. -/
@[expose] def layer (M N : Finset Key) (b : Bool) : Finset Key := if b then N else M

/-- Sums on the literal physical rows and both actual choices of tied
column bit; the two copies of a shared key are different coordinates. -/
@[expose] def relation (q : ℂ) (X Y M N : Finset Key) (l f : Bool) : Prop :=
  ∃ u v : Key → ℂ,
    ((∃ x ∈ X, u x ≠ 0) ∨ (∃ y ∈ Y, v y ≠ 0)) ∧
    ∀ b : Bool, ∀ t ∈ layer M N b,
      (∑ x ∈ X, u x * entry q (label l x) (label (bitAt f b) t)) +
      (∑ y ∈ Y, v y * entry q (label (!l) y) (label (bitAt f b) t)) = 0

theorem relation_iff (q : ℂ) (X Y M N : Finset Key) (l f : Bool) :
    relation q X Y M N l f ↔
      (∃ u v : Key → ℂ,
        ((∃ x ∈ X, u x ≠ 0) ∨ (∃ y ∈ Y, v y ≠ 0)) ∧
        ∀ b : Bool, ∀ t ∈ layer M N b,
          (∑ x ∈ X, u x * entry q (label l x) (label (bitAt f b) t)) +
          (∑ y ∈ Y, v y * entry q (label (!l) y) (label (bitAt f b) t)) = 0) := Iff.rfl

end Cyc22.Shared93.Dual
