module

public import Cyc22PaleyEightNoSpareFourRecurrence

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.EightField

namespace NoSpare

open CentralFold CentralFold.TripleJets

open CentralFold.QuadJets CentralFold.QuadJets.Seven.Exterior

namespace FourCut

open FiveCut

variable {s b c d b' c' d' p r u v w : F}

theorem flat_relation (left : Rec s b c d 0 r u v w)
    (right : Rec (-s) b' c' d' 0 r u v w) (hr : r ≠ 0) :
    s = 0 ∧ b' = b ∧ c' = c := by
  have hs : s = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (by decide : (2:F) ≠ 0) hr)
    linear_combination right.fourth - left.fourth
  subst s
  have hb : b' = b := by
    apply mul_left_cancel₀ hr
    linear_combination right.fifth - left.fifth
  subst b'
  refine ⟨rfl,rfl,?_⟩
  apply mul_left_cancel₀ hr
  linear_combination right.sixth - left.sixth

theorem sloped_relation (left : Rec s b c d p 0 u v w)
    (right : Rec (-s) b' c' d' p 0 u v w) (hp : p ≠ 0) :
    b' = b ∧ c' = c+2*s*b ∧ d' = d+2*s*(s*b+c) := by
  have hb : b' = b := by
    apply mul_left_cancel₀ hp
    linear_combination right.fourth - left.fourth
  subst b'
  refine ⟨rfl,?_,?_⟩
  · apply mul_left_cancel₀ hp
    linear_combination right.fifth - left.fifth - 2*s*left.fourth
  apply mul_left_cancel₀ hp
  linear_combination right.sixth - left.sixth - 2*s*left.fifth - 2*s^2*left.fourth

/-- Three omitted roots and a pair of quartics differing only in
the constant term. This branch will be excluded separately. -/
abbrev Flat (X Y : Keys) :=
  ∃ b c d d' : F, FourRoots X 0 b c d ∧ FourRoots Y 0 b c d'

/-- Two opposite shifts of the same monic cubic, with a common
additive level. This parametrization still carries the row order. -/
abbrev Sloped (X Y : Keys) :=
  ∃ b c d : F, FourRoots X 1 b (-b-c) (d+c) ∧ FourRoots Y (-1) b (b-c) (d-c)

theorem sloped {X Y C D : Keys} (f : Normal X Y C D)
    (l : FourRoots X (tot X) b c d)
    (rgt : FourRoots Y (-tot X) b' c' d')
    (a : Rec (tot X) b c d p 0 u v w)
    (z : Rec (-tot X) b' c' d' p 0 u v w) (hp : p ≠ 0) :
    tot X = 1 ∧ Sloped X Y := by
  obtain ⟨hb,hc,hd⟩ := sloped_relation a z hp
  subst b'
  subst c'
  subst d'
  rcases f.x01 with h | h
  · simp only [h,neg_zero,mul_zero,zero_mul,add_zero] at l rgt
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < X.card by rw [f.x]; decide)
    exact (Finset.disjoint_left.mp f.dis hx ((rgt x).mpr ((l x).mp hx))).elim
  rw [h] at l rgt
  refine ⟨h,b,-(b+c),d+(b+c),?_,?_⟩
  · rw [show -b - -(b+c) = c by ring,show d+(b+c) + -(b+c) = d by ring]
    exact l
  rw [show b - -(b+c) = c+2*1*b by ring,
    show d+(b+c) - -(b+c) = d+2*1*(1*b+c) by ring]
  exact rgt

end FourCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
