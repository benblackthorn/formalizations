module

public import Cyc22SquareTenSquareJet

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.CentralFold
  renaming CoeffRow → Signs

open Legendre.Kary.Signed.C22PrimeNewton renaming F → Z

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Regular

open Cyc22.LengthInterface

namespace Singleton

open Lag.Five

namespace Decade
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Sound (wave)
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Short
  (wave_order wave_pow)
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Jet
  (series E1 E2 E3 E4 series_pow integral_divisor phi B)
open Polynomial
namespace Residue

variable {q : ℂ} {w : Frame.MapKey} {σ : Signs} {f g h u : Ray11}
  {a b c p : Z} {i j : ℕ}

/-- Two by two determinant at the negative hole positions. -/
@[expose] noncomputable def bracket (d e : Z) (f g : Ray11) : ℂ :=
  f (-d)*g (-e)-f (-e)*g (-d)

theorem Tune.opp (x : Tune q w f i a) (d : Z) :
    Lead q w (f (-d)) i (flip a i * d^i) := by
  have t := x (-d)
  have eq : a*(-d)^i = flip a i * d^i := by
    rw [show -d = (-1:Z)*d by ring,mul_pow,flip,mul_assoc]
  rw [eq] at t
  exact t

theorem bracket_lead (d e : Z) (x : Tune q w f i a) (y : Tune q w g j b) :
    Lead q w (bracket d e f g) (i+j)
      (flip a i * flip b j * (d^i*e^j-e^i*d^j)) := by
  have m := ((x.opp d).mul (y.opp e)).sub ((x.opp e).mul (y.opp d))
  rw [show (flip a i * d^i) * (flip b j * e^j) -
      (flip a i * e^i) * (flip b j * d^j) =
      flip a i * flip b j * (d^i*e^j-e^i*d^j) by ring] at m
  exact m

/-- Vanishing of the three-column determinant using the two holes and a signed scan. -/
@[expose] def TriZero (σ : Signs) (d e : Z) (f g h u : Ray11) : Prop :=
  bracket d e f g * scan σ h u - bracket d e f h * scan σ g u +
    bracket d e g h * scan σ f u = 0

theorem triple_zero (hq : IsPrimitiveRoot q 22) {d e : Z}
    (z : TriZero σ d e f g h u) (x : Tune q w f 0 a) (y : Tune q w g 1 b)
    (v : Tune q w h i c) (r : Tune q w u j p)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hp : p ≠ 0)
    (lt : 1+(i+j) < 10) :
    (e-d)*digit σ (i+j) - (e^i-d^i)*digit σ (1+j) +
      (d*e^i-e*d^i)*digit σ j = 0 := by
  have m := (bracket_lead d e x y).mul (tune_scan σ v r)
  have n := ((bracket_lead d e x v).mul (tune_scan σ y r)).regrade
    (show (0+i)+(1+j) = 1+(i+j) by omega)
  have l := ((bracket_lead d e y v).mul (tune_scan σ x r)).regrade
    (show (1+i)+(0+j) = 1+(i+j) by omega)
  have hit := ((m.sub n).add l).vanish hq lt z
  simp only [zero_add,pow_zero,pow_one,one_mul] at hit
  have eq : flip a 0 * flip b 1 * flip c i * p *
      ((e-d)*digit σ (i+j) - (e^i-d^i)*digit σ (1+j) +
        (d*e^i-e*d^i)*digit σ j) = 0 := by
    refine Eq.trans ?_ hit
    unfold flip
    ring
  exact (mul_eq_zero.mp eq).resolve_left
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (flip_ne ha 0) (flip_ne hb 1)) (flip_ne hc i)) hp)

end Residue

end Decade

end Singleton

end Regular

end Grading

end Cyc22.Rect
