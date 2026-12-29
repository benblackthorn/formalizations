module

public import Cyc22EraseLiveThreeSorted

public section

/- Zero tilt is not a common-centre hypothesis. Keep the first moment
   shift in both high equations on M={2,5,7,10}. -/
open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Mix
open scoped BigOperators Classical
open Moment

/-- Sum coordinate of a pair of residues. -/
@[expose] def along (x y : Axis) := x+y
/-- Difference between the means of the two triads. -/
@[expose] def diff (t s : Triad) := mean t-mean s
/-- Twice the mean of the second triad. -/
@[expose] def twice (s : Triad) := 2*mean s

theorem row_sums :
    leading symmetric=0 ∧ drift symmetric=0 ∧
    bill symmetric (fun x y => along x y^2)=6 ∧
    bill symmetric (fun x y => along x y^3)=7 ∧
    uv symmetric=10 ∧ vu symmetric=10 ∧ ef symmetric=10 ∧ fe symmetric=10 ∧
    bill symmetric (fun x y => along x y*mass2 (L x y))=2 ∧
    bill symmetric (fun x y => along x y*mass2 (H x y))=7 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide

theorem squares_bill (t s : Triad) :
    bill symmetric (fun x y => d1 (L x y) (H x y) t s^2) = 6 * diff t s^2 := by
  obtain ⟨a,b,c,_⟩ := row_sums
  change bill symmetric along=0 at b
  have e (x y : Axis) : d1 (L x y) (H x y) t s^2 =
      along x y^2*diff t s^2 + along x y*(2*diff t s*twice s) + twice s^2 := by
    rw [first_signal]
    unfold along diff twice
    ring
  simp only [e,plus_bill,right_bill,flat_bill a,b,c,zero_mul,add_zero]

theorem cubes_bill (t s : Triad) :
    bill symmetric (fun x y => d1 (L x y) (H x y) t s^3) =
      7*diff t s^3 + 6*(3*diff t s^2*twice s) := by
  obtain ⟨a,b,c,d,_⟩ := row_sums
  change bill symmetric along=0 at b
  have e (x y : Axis) : d1 (L x y) (H x y) t s^3 =
      along x y^3*diff t s^3 + along x y^2*(3*diff t s^2*twice s) +
      along x y*(3*diff t s*twice s^2) + twice s^3 := by
    rw [first_signal]
    unfold along diff twice
    ring
  simp only [e,plus_bill,right_bill,flat_bill a,b,c,d,zero_mul,add_zero]

theorem crossed_bill (t s : Triad) :
    bill symmetric (fun x y => d1 (L x y) (H x y) t s*d2 (L x y) (H x y) t s) =
      2*(diff t s*p t)+7*(diff t s*p s) + (10*p t+10*p s)*twice s := by
  obtain ⟨_,_,_,_,u,v,_,_,z,w⟩ := row_sums
  have e (x y : Axis) : d1 (L x y) (H x y) t s*d2 (L x y) (H x y) t s =
      along x y*mass2 (L x y)*(diff t s*p t) +
      along x y*mass2 (H x y)*(diff t s*p s) + d2 (L x y) (H x y) t s*twice s := by
    rw [first_signal]
    unfold d2 p along diff twice
    ring
  simp only [e,plus_bill,right_bill,z,w,second_bill,u,v]

/-- Quadratic and cubic compatibility equations in the centered triad invariants. -/
@[expose] def SymOK (t s : Triad) : Prop :=
  10*p t+10*p s - 6*diff t s^2*6 = 0 ∧
  10*r t+10*r s -
    (2*(diff t s*p t)+7*(diff t s*p s)+(10*p t+10*p s)*twice s)*10 +
    (7*diff t s^3+6*(3*diff t s^2*twice s))*20 = 0

theorem both_digits {t s : Triad} (z : Checked symmetric t s) : SymOK t s := by
  obtain ⟨_,_,_,_,u,v,f,g,_,_⟩ := row_sums
  constructor
  · have e (x y : Axis) : probe8 (L x y) (H x y) t s =
        d2 (L x y) (H x y) t s - d1 (L x y) (H x y) t s^2*6 := by
      rw [probe8]; ring
    simpa only [e,minus_bill,right_bill,squares_bill,second_bill,u,v] using z.eighth
  have e (x y : Axis) : probe9 (L x y) (H x y) t s =
      d3 (L x y) (H x y) t s - (d1 (L x y) (H x y) t s*d2 (L x y) (H x y) t s)*10 +
      d1 (L x y) (H x y) t s^3*20 := by
    rw [probe9]; ring
  simpa only [e,plus_bill,minus_bill,right_bill,crossed_bill,cubes_bill,third_bill,f,g]
    using z.ninth

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Mix
end
