module

public import Cyc22PaleyBandSixUpperTieSextic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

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

namespace Tied

/-- Vanishing of the low remainders in the tied strip calculation. -/
structure Read (r a b c d e : F) (f : Tape) (j : ℕ) : Prop where
  c0 : r0 r a b e f j = 0
  c1 : r1 r a b d e f j = 0
  c2 : r2 r a b c d e f j = 0
  c3 : r3 r a b c d e f j = 0
  c4 : r4 r a b c d f j = 0
  c5 : r5 r a b c f j = 0

variable {P N : Keys} {r a b c d e m A B C D : F} {f g : Tape}

theorem project (s : Six (P ∪ N) r a b c d e)
    (t : FiveLaw P N m A B C D f g) (j : ℕ) (hj : 0 < j) (hk : j ≤ 5) :
    Read r a b c d e f j := by
  let w : ℕ → F := fun i =>
    if i = 0 then r0 r a b e f j else
    if i = 1 then r1 r a b d e f j else
    if i = 2 then r2 r a b c d e f j else
    if i = 3 then r3 r a b c d e f j else
    if i = 4 then r4 r a b c d f j else r5 r a b c f j
  have h := recover s.size w (by
    intro x hx
    have he := vanish t j hj hk x hx
    rw [reduction r a b c d e f j x,s.root x hx,zero_mul,add_zero] at he
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,pow_one,mul_one]
    exact he)
  exact ⟨h 0 (by decide),h 1 (by decide),h 2 (by decide),
    h 3 (by decide),h 4 (by decide),h 5 (by decide)⟩

theorem first (s : Six (P ∪ N) r a b c d e) (t : FiveLaw P N m A B C D f g) :
    f 1 0 = 0 ∧ f 1 1 = 0 ∧ f 1 2 = 0 ∧ f 1 3 = 0 ∧ f 1 4 = 0 ∧ f 1 5 = 0 := by
  obtain ⟨p₀,p₁,p₂,p₃,p₄,p₅⟩ := project s t 1 (by decide) (by decide)
  simp only [r0,r1,r2,r3,r4,r5,u6,u7,u8,u9,t.x.far 1 6 (by decide),
    t.x.far 1 7 (by decide),t.x.far 1 8 (by decide),t.x.far 1 9 (by decide),
    mul_zero,sub_zero] at p₀ p₁ p₂ p₃ p₄ p₅
  exact ⟨p₀,p₁,p₂,p₃,p₄,p₅⟩

theorem second (s : Six (P ∪ N) 0 a b c d e) (t : FiveLaw P N m A B C D f g) :
    f 2 5 = 0 := by
  have h := (project s t 2 (by decide) (by decide)).c5
  simp only [r5,u7,u8,u9,t.x.far 2 7 (by decide),t.x.far 2 8 (by decide),
    t.x.far 2 9 (by decide),zero_mul,mul_zero,sub_zero] at h
  exact h

end Tied

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
