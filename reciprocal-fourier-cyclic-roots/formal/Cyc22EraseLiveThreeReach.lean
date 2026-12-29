module

public import Cyc22EraseLiveThreeHorizon

public section

/- Six direct and eight simultaneous-complement addresses. Each step has
   its own physical inverse; the offset is a site, not just an 11-key. -/
open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Order
open scoped BigOperators Classical
open Cyc22.LengthInterface.Boundary

/-- Scene, two ordered keys and their recovered dyad. -/
abbrev Ticket := Scene × Axis × Axis × Dyad
/-- List of allowed scene and recovered-dyad combinations. -/
abbrev Known (k : Ticket) : Prop :=
  k = ((3,4,5,6),6,10,3,4) ∨
  k = ((3,4,5,6),2,6,8,9) ∨
  k = ((3,2,4,9),9,10,3,4) ∨
  k = ((3,2,4,9),2,3,8,9) ∨
  k = ((3,2,4,9),8,9,3,7) ∨
  k = ((3,2,4,9),3,4,5,9) ∨
  k = ((2,3,5,6),5,9,3,4) ∨
  k = ((2,3,5,6),3,7,8,9) ∨
  k = ((2,7,8,10),5,9,3,4) ∨
  k = ((2,7,8,10),3,7,8,9) ∨
  k = ((3,2,6,7),5,6,3,4) ∨
  k = ((3,2,6,7),6,7,8,9) ∨
  k = ((3,2,6,7),4,7,2,5) ∨
  k = ((3,2,6,7),5,8,7,10)

theorem hit (i : Triple.Index) (d j e f l h : G) (a : d*j=1) (b : f*l=1)
    {R C : Finset G}
    (row : ∀ x : G, d*x+e ∈ R ↔ x ∈ Triple.A i)
    (col : ∀ x : G, f*x+h ∈ C ↔ x ∈ Triple.V i) : Hit R C := by
  let g : Gate.Step := (⟨d,j,a,by rw [mul_comm,a]⟩,e)
  let k : Gate.Step := (⟨f,l,b,by rw [mul_comm,b]⟩,h)
  refine ⟨i,g,k,?_,?_⟩
  · ext x
    rw [LiveTwo.at_pull]
    exact row x
  · ext x
    rw [LiveTwo.at_pull]
    exact col x

theorem reach {k : Ticket} (ok : Known k) :
    Located (Rkeys k.2.2.2 {k.2.1,k.2.2.1}) (Ckeys k.1.1 k.1.2) := by
  rcases ok with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl (hit 0 9 5 8 9 5 16 (by decide) (by decide) (by decide) (by decide))
  · exact Or.inl (hit 0 13 17 4 9 5 16 (by decide) (by decide) (by decide) (by decide))
  · exact Or.inl (hit 1 17 13 4 9 5 16 (by decide) (by decide) (by decide) (by decide))
  · exact Or.inl (hit 1 5 9 8 9 5 16 (by decide) (by decide) (by decide) (by decide))
  · exact Or.inl (hit 2 17 13 14 9 5 16 (by decide) (by decide) (by decide) (by decide))
  · exact Or.inl (hit 2 5 9 20 9 5 16 (by decide) (by decide) (by decide) (by decide))
  · exact Or.inr (hit 0 13 17 7 13 17 1 (by decide) (by decide) (by decide) (by decide))
  · exact Or.inr (hit 0 9 5 5 13 17 1 (by decide) (by decide) (by decide) (by decide))
  · exact Or.inr (hit 0 13 17 7 9 5 1 (by decide) (by decide) (by decide) (by decide))
  · exact Or.inr (hit 0 9 5 5 9 5 1 (by decide) (by decide) (by decide) (by decide))
  · exact Or.inr (hit 1 5 9 11 1 1 5 (by decide) (by decide) (by decide) (by decide))
  · exact Or.inr (hit 1 17 13 1 1 1 5 (by decide) (by decide) (by decide) (by decide))
  · exact Or.inr (hit 2 7 19 11 1 1 5 (by decide) (by decide) (by decide) (by decide))
  · exact Or.inr (hit 2 15 3 1 1 1 5 (by decide) (by decide) (by decide) (by decide))

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Order
end
