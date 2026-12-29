module

public import Order25LoopFlux
import Order25LoopRank
import Order25ActorIdentity

/-! Count phase classes for simultaneous row and fibre shifts. -/

public section

noncomputable section
namespace Order25.RowIncidence.Geometry.Loop
attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact
open CountAct Module
open Reversal (plain)
open LegendrePairs.Order25.Lines.Orbit (mass)
open scoped Classical

/-- The number of fixed phase classes for the path starting with direction l. -/
def cost (l : Line) : ℕ := 5 ^ finrank F ↥(held l)

theorem mass_cost (l : Line) : mass pair (path l) = cost l :=
  (actual l).trans (weight _)

/-- The single choice of the identity permutation as initial direction. -/
abbrev First := {l : Line // l=plain}
/-- The five possible initial directions other than the identity permutation. -/
abbrev Rest := {l : Line // l≠plain}

theorem count_first : Fintype.card First = 1 := by
  let u : Unit ≃ First :=
    ⟨fun _ => ⟨plain,rfl⟩,fun _ => (),fun x => by cases x; rfl,
      fun y => Subtype.ext y.property.symm⟩
  exact (Fintype.card_congr u).symm.trans (by decide)

theorem count_rest : Fintype.card Rest = 5 := by
  have h := Fintype.card_subtype_compl (fun l : Line => l=plain)
  rw [sizes.2.2,count_first] at h
  exact h

theorem weighted : (∑ l : Line, cost l) = 250 := by
  have f (x : First) : cost x.val = 125 := by
    rw [cost,x.property,rank_plain]; decide
  have r (x : Rest) : cost x.val = 25 := by
    rw [cost,rank_other _ x.property]; decide
  rw [split_sum (fun l : Line => l=plain)]
  rw [Subsingleton.elim (Subtype.fintype (fun l : Line => l = plain))
    (Fintype.subtypeEq plain)]
  simp only [f,r,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,count_first,count_rest]; decide

/-- The simultaneous directed shifts; no separation into two fixed subspaces. -/
theorem simultaneous : score (Walk.step,translation 1) = 250 :=
  (via pair catalog cost mass_cost).trans weighted

end Order25.RowIncidence.Geometry.Loop
