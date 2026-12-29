module

public import Order25GapPairRigidFibre
import Mathlib.SetTheory.Cardinal.Finite

public section

/- Use Quot of the two actual relations. No cardinalities of the original
   carrier, parameter orbit sizes or free-action hypotheses are needed. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.Counts

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

/-- Identify the quotient with its complete set of labels via a representative for each. -/
def equivalence {T : Type} (R : Attainer → Attainer → Prop)
    (f : Attainer → T) (s : T → Attainer) (right : ∀ t, f (s t) = t)
    (iff_read : ∀ A B, R A B ↔ f A = f B) : Quot R ≃ T where
  toFun := Quot.lift f (fun A B h => (iff_read A B).mp h)
  invFun t := Quot.mk R (s t)
  left_inv := by
    intro x
    induction x using Quot.ind with
    | _ A =>
      change Quot.mk R (s (f A)) = Quot.mk R A
      exact Quot.sound ((iff_read _ _).mpr (right (f A)))
  right_inv t := right t

/-- Two orientations for each of thirteen triples index the ordinary equality classes. -/
def ordinaryEquiv : Quot GapData.ordinary ≃ Label :=
  equivalence GapData.ordinary label present label_present ordinary_iff

/-- Adjoining transpose leaves one equality class per normalized nonzero triple. -/
def extendedEquiv : Quot GapData.extended ≃ Fin 13 :=
  equivalence GapData.extended wide (fun i => present (i,false)) wide_present extended_iff

theorem ordinary_count : Nat.card (Quot GapData.ordinary) = 26 := by
  rw [Nat.card_congr ordinaryEquiv,Nat.card_eq_fintype_card]
  decide

theorem extended_count : Nat.card (Quot GapData.extended) = 13 := by
  rw [Nat.card_congr extendedEquiv,Nat.card_eq_fintype_card]
  decide

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.Counts
end
