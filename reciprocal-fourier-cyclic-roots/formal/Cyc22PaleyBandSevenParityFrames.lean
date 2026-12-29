module

public import Cyc22PaleyBandSevenParityMap

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace Parity

/-- Row exponents (0,1,u,v), in this physical order after a change
of origin and step. No sign quotient is taken on the last two forms. -/
inductive Kind where
  | straight
  | gap
  | fifth
  | sixth
  deriving DecidableEq

/-- Third point of the standard frame for a given kind. -/
@[expose] def Kind.u : Kind → ℕ
  | .gap => 3
  | _ => 2

/-- Fourth point of the standard frame for a given kind. -/
@[expose] def Kind.v : Kind → ℕ
  | .straight => 3
  | .gap => 4
  | .fifth => 5
  | .sixth => 6

/-- Four-point representative starting at zero and one for each kind. -/
@[expose] def Kind.frame (t : Kind) : Panel :=
  ⟨0,1,t.u,t.v,zero_ne_one,by cases t <;> decide,by cases t <;> decide,
    by cases t <;> decide,by cases t <;> decide,by cases t <;> decide⟩

/-- Field value assigned to each of the four frame kinds. -/
@[expose] def Kind.price : Kind → F
  | .straight => 8
  | .gap => 1
  | .fifth => 6
  | .sixth => 10

theorem Kind.price_injective : Function.Injective Kind.price := by
  intro s t
  cases s <;> cases t <;> decide

theorem Kind.calibration (t : Kind) :
    moment t.frame.points 2 ≠ 0 ∧
    moment t.frame.points 4 = t.price * (moment t.frame.points 2)^2 ∧
    (moment t.frame.points 3 = 0 ↔ t = .straight ∨ t = .gap) := by
  simp only [moment,Panel.sum,Panel.centre,Panel.total,Kind.frame]
  cases t <;> decide

/-- Ratio of the fourth centered moment to the squared second moment. -/
@[expose] def centeredRatio (S : Keys) : F :=
  moment S 4 / (moment S 2)^2

theorem Panel.invariant_move (p : Panel) (b a : F) (ha : a ≠ 0) :
    centeredRatio (p.move b a ha).points = centeredRatio p.points := by
  rw [centeredRatio,centeredRatio,p.moment_move,p.moment_move,mul_pow,
    ← pow_mul,show 2 * 2 = (4 : ℕ) from rfl,mul_div_mul_left _ _ (pow_ne_zero 4 ha)]

theorem Kind.read (t : Kind) : centeredRatio t.frame.points = t.price := by
  have h := t.calibration
  rw [centeredRatio,h.2.1,mul_div_cancel_right₀ _ (pow_ne_zero 2 h.1)]

/-- The direct form is centered by the same mean as its image, rather
than by any prior choice of a distinguished member. -/
@[expose] def draw (t : Kind) (k d : F) (hd : d ≠ 0) : Panel :=
  t.frame.move (k-d*centre t.frame.points) d hd

theorem draw_centre (t : Kind) (k d : F) (hd : d ≠ 0) :
    centre (draw t k d hd).points = k := by
  rw [draw,Panel.centre_move,sub_add_cancel]

theorem draw_invariant (t : Kind) (k d : F) (hd : d ≠ 0) :
    centeredRatio (draw t k d hd).points = t.price := by
  rw [draw,Panel.invariant_move,t.read]

theorem draw_moment (t : Kind) (k d : F) (hd : d ≠ 0) (n : ℕ) :
    moment (draw t k d hd).points n = d^n * moment t.frame.points n := by
  rw [draw,Panel.moment_move]

end Parity

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
