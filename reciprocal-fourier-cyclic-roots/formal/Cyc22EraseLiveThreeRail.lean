module

public import Cyc22EraseLiveThreeTripleSum

public section

/- A field element parameterizes the missing pair after rho_0=0.
   The branch with zero total weight solves for its sum, not product. -/
open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Moment
open scoped BigOperators Classical
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- Sum of the normalized dyad polynomial over the three keys. -/
@[expose] def base0 (b : Triad) := tri b (prod P)
/-- First weighted moment of the normalized dyad polynomial on the three keys. -/
@[expose] def base1 (b : Triad) := tri b (fun x => prod P x * x)
/-- Second weighted moment of the normalized dyad polynomial on the three keys. -/
@[expose] def base2 (b : Triad) := tri b (fun x => prod P x * x^2)

/-- Candidate ordered dyad reconstructed from three base moments and a free residue. -/
@[expose] def choosePair (b : Triad) (l : Axis) : Dyad :=
  if base0 b = 0 then arrange (base2 b * inverse11 (base1 b)) l
  else arrange l ((l * base1 b - base2 b)*inverse11 (base0 b))

variable {b : Triad} {r : Dyad}

theorem row_eq (z : sm b r = 0) :
    base2 b - (r.1+r.2)*base1 b + r.1*r.2*base0 b = 0 := by
  calc
    _ = sm b r := by
      unfold sm base2 base1 base0 tri pad
      simp only [prod]
      ring
    _ = _ := z

theorem second (sep : Separate b) (e : b.1 ∉ Triple.pair P)
    (z : sm b r = 0) (zero : base0 b = 0) : base1 b ≠ 0 := by
  have f := row_eq z
  intro bad
  have g : base2 b = 0 := by simpa [zero,bad] using f
  apply mul_ne_zero (mul_ne_zero (pair_nonzero e) (sub_ne_zero.mpr sep.1))
    (sub_ne_zero.mpr sep.2.1)
  calc
    _ = base2 b - (b.2.1+b.2.2)*base1 b + b.2.1*b.2.2*base0 b := by
      unfold base2 base1 base0 tri
      ring
    _ = _ := by rw [zero,bad,g]; ring

theorem rail_index (ord : r.1.val < r.2.val) (sep : Separate b)
    (e : b.1 ∉ Triple.pair P) (z : sm b r = 0) :
    ∃ l : Axis, choosePair b l = r := by
  have h := row_eq z
  by_cases a : base0 b = 0
  · have u := second sep e z a
    have l : base2 b = (r.1+r.2)*base1 b := by
      rw [a,mul_zero,add_zero] at h
      exact sub_eq_zero.mp h
    refine ⟨r.1*r.2,?_⟩
    rw [choosePair,ite_eq_left a,l,mul_assoc,undo11 _ u,mul_one,roots11 _ _ ord]
  · have l : (r.1+r.2)*base1 b - base2 b = r.1*r.2*base0 b := by
      calc
        _ = r.1*r.2*base0 b - (base2 b - (r.1+r.2)*base1 b + r.1*r.2*base0 b) := by ring
        _ = _ := by rw [h,sub_zero]
    refine ⟨r.1+r.2,?_⟩
    rw [choosePair,ite_eq_right a,l,mul_assoc (r.1*r.2),undo11 _ a,mul_one,roots11 _ _ ord]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Moment
end
