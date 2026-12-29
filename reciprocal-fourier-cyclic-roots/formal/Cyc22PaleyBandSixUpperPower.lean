module

public import Cyc22EraseFiveMasks
public import Cyc22PaleyBandSixUpperRules
public import Cyc22PaleyBandSixUpperRecover

public section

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

namespace Reduce

/-- Four coefficients representing a polynomial of degree at most three. -/
abbrev Block := Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Five.Quad
/-- Evaluation of a block in ascending order of powers. -/
abbrev value (u : Block) (x : F) :=
  u.1+u.2.1*x+u.2.2.1*x^2+u.2.2.2*x^3

/-- Multiplication by the variable reduced by the given quartic relation. -/
abbrev roll (m a b c : F) (u : Block) : Block :=
  (-c*u.2.2.2,u.1-b*u.2.2.2,u.2.1-a*u.2.2.2,u.2.2.1+m*u.2.2.2)

/-- Successive reductions starting from the cubic monomial. -/
@[expose] def rolled (m a b c : F) : ℕ → Block
  | 0 => (0,0,0,1)
  | n+1 => roll m a b c (rolled m a b c n)

variable {M : Keys} {m a b c : F}

theorem roll_eval (e : Quartic M m a b c) {x : F} (hx : x ∈ M) (u : Block) :
    value (roll m a b c u) x = value u x * x := by
  calc
    _ = u.1*x + u.2.1*x^2 + u.2.2.1*x^3 +
        u.2.2.2*(m*x^3-a*x^2-b*x-c) := by
      simp only [value]
      ring
    _ = _ := by
      rw [← e x hx,value]
      ring

theorem rolled_eval (e : Quartic M m a b c) {x : F} (hx : x ∈ M) (n : ℕ) :
    value (rolled m a b c n) x = x^(3+n) := by
  induction n with
  | zero => simp [rolled,value]
  | succ i ih =>
    rw [rolled,roll_eval e hx,ih,← pow_succ]
    rfl

/-- A necessary coefficient equality, checked on the four original,
distinct roots. No list of possible root sets is an input. -/
theorem field_cut (hm : M.card = 4) (e : Quartic M m a b c) :
    rolled m a b c 8 = (0,1,0,0) := by
  let u := rolled m a b c 8
  let w : ℕ → F := fun i => if i = 0 then u.1 else if i = 1 then u.2.1-1
    else if i = 2 then u.2.2.1 else u.2.2.2
  have h : ∀ x ∈ M, value u x = x := by
    intro x hx
    exact (rolled_eval e hx 8).trans ((show ∀ y : F, y^11 = y by decide) x)
  have p := recover hm w (by
    intro x hx
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,pow_one,mul_one]
    change u.1+(u.2.1-1)*x+u.2.2.1*x^2+u.2.2.2*x^3 = 0
    calc
      _ = value u x-x := by rw [value]; ring
      _ = 0 := sub_eq_zero.mpr (h x hx))
  have he : u.2.1-1 = 0 := p 1 (by decide)
  exact Prod.ext (p 0 (by decide)) (Prod.ext (sub_eq_zero.mp he)
    (Prod.ext (p 2 (by decide)) (p 3 (by decide))))

end Reduce

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
