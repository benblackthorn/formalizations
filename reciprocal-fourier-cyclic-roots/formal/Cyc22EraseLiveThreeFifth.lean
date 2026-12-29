module

public import Cyc22EraseLiveThreeRigid

public section

/- Discharge the entire two-repeat row under the original width-three
   normalization. The only remaining arm here is the smaller repeat test. -/
open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Order
open scoped BigOperators Classical
open Moment

private theorem screen_entry {r : Dyad} {M : Finset Axis} {y : Axis} {s b : Triad}
    (which : y = 2 ∨ y = 3) (inc : r.1.val < r.2.val) (ord : Rise s)
    (legal : Legal r M y s) (size : M.card = 3)
    (empty : (Triple.triple (I y) ∩ Triple.triple s).card = 0)
    (pass : Pass r M y s) (a : First.flat (stroke P r (I y) s M))
    (sep : Separate b) (key : Rise b) (mu : M = Triple.triple b) :
    Confirm ((b,r),y,s) := by
  have off : b.1 ∉ Triple.pair P :=
    fun e => Finset.disjoint_left.mp legal.pm e (by rw [mu]; simp [Triple.triple])
  have cuts := cut_all sep mu legal a empty
  obtain ⟨zero,whereas⟩ := top_pair sep mu pass
  obtain ⟨small,large⟩ := pass_wheel (turns key off) sep mu legal inc zero
  by_cases z : sl b r = 0
  · have ref := rigid_column which ord legal size empty pass a sep mu z
    exact from_rigid (small z) ref cuts
  · have e := whereas.resolve_left z
    have scene := horizon which ord empty e
    exact from_loose (large z (compatible scene e zero cuts)) scene cuts

private theorem screen_located {r : Dyad} {M : Finset Axis} {y : Axis} {s b : Triad}
    (mu : M = Triple.triple b) (ok : Confirm ((b,r),y,s)) : Located (Rkeys r M) (Ckeys y s) := by
  subst M
  exact reach5 (k := ((b,r),y,s)) ok

theorem screen5 : Fifth := by
  intro r M y s which inc ord legal size empty pass a
  refine (increasing_three M size).elim ?_
  intro b e
  exact screen_located e.2.2 (screen_entry which inc ord legal size empty pass a e.1 e.2.1 e.2.2)

theorem two_repeated : DisjointTop := remaining4 screen5

theorem ready_two {q : ℂ} {R C : Finset G}
    (hq : IsPrimitiveRoot q 22) (seat : Ready R C) (live : Live q R C)
    (two : (doubled R).card = 2) : Radial q R C := by
  obtain ⟨y,st,it⟩ := short_key seat.1.narrow seat.1.beginKeys.1 seat.1.beginKeys.2
  obtain ⟨s,ss,ord,js⟩ := increasing_three (holes C)
    ((complementary C seat.1.col).1.trans seat.1.narrow)
  exact Fixed.at_visit hq live
    (visit (disjoint_visit two_repeated hq seat live two st ss ord it js))

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Order
end
