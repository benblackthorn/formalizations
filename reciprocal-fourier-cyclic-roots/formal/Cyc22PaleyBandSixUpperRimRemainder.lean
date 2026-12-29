module

public import Cyc22PaleyBandSixUpperPower
import Cyc22ReverseMirrorTests
public import Cyc22PaleyBandSixUpperRimFifth

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Mirror
  renaming test_four → four_cut

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace BandSix

open SixField

namespace Upper

open IntegralJet

namespace Rim

open Tied

/-- Four-entry field vector used for the rim recurrence. -/
abbrev Vector4 :=
  @Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSix.Upper.Reduce.Block

/-- One recurrence step on the four rim coefficients. -/
@[expose] def advance (s A B : F) : Vector4 → Vector4
  | (a,b,c,d) => (-B*d,a-s*d,b-A*d,c+s*d)

/-- Iterated rim recurrence starting at the cubic monomial. -/
@[expose] def stripAt (s A B : F) : ℕ → Vector4
  | 0 => (0,0,0,1)
  | n+1 => advance s A B (stripAt s A B n)

/-- Evaluation of the cubic encoded by a rim vector. -/
abbrev cubic (v : Vector4) (x : F) :=
  v.1 + v.2.1*x + v.2.2.1*x^2 + v.2.2.2*x^3

variable {P : Keys} {s A B x : F}

theorem advance_eval (p : Quartic P s A s B) (hx : x ∈ P) (v : Vector4) :
    cubic (advance s A B v) x = cubic v x * x := by
  obtain ⟨a,b,c,d⟩ := v
  calc
    _ = cubic (a,b,c,d) x * x - d*(x^4-s*x^3+A*x^2+s*x+B) := by
      simp only [cubic,advance]
      ring
    _ = _ := by rw [p x hx]; ring

theorem strip_eval (p : Quartic P s A s B) (hx : x ∈ P) (n : ℕ) :
    cubic (stripAt s A B n) x = x^(3+n) := by
  induction n with
  | zero =>
    simp only [stripAt,cubic]
    ring
  | succ n ih =>
    rewrite [stripAt,advance_eval p hx,ih,← pow_succ]
    rfl

/-- Multiplying X³ by X eight times on the actual four roots
must give the four coefficients of X. -/
theorem identity_cut (hp : P.card = 4) (p : Quartic P s A s B) :
    stripAt s A B 8 = (0,1,0,0) := by
  let v := stripAt s A B 8
  have hh := four_cut hp v.1 (v.2.1-1) v.2.2.1 v.2.2.2 (by
    intro x hx
    calc
      _ = cubic v x-x := by rw [cubic]; ring
      _ = 0 := by
        change cubic (stripAt s A B 8) x-x = 0
        rw [strip_eval p hx]
        exact sub_eq_zero.mpr ((by decide : ∀ t : F, t^11 = t) x))
  change v = _
  exact Prod.ext hh.1 (Prod.ext (sub_eq_zero.mp hh.2.1) (Prod.ext hh.2.2.1 hh.2.2.2))

end Rim

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
