module

public import Cyc22PaleyBandSixUpperRadii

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

variable {P N : Keys} {u v w z : F}

theorem read_X {l : F} (hl : l ≠ 0) (h : Three P (4*l^2) (5*l^3)) :
    P = X (-3*l) l := by
  refine roots_unique h ⟨(row_sizes (-3*l) hl).1,?_⟩
  intro x hx
  simp only [X,Finset.mem_insert,Finset.mem_singleton] at hx
  have e : (x-l)*(x-2*l)*(x+3*l) = 0 := by
    rcases hx with rfl|rfl|rfl <;> ring
  calc
    _ = (x-l)*(x-2*l)*(x+3*l)+11*l^2*(x-l) := by ring
    _ = 0 := by rw [e,show (11:F)=0 by decide]; ring

theorem read_Y {l : F} (hl : l ≠ 0) (h : Three N (4*l^2) (-(5*l^3))) :
    N = Y (-3*l) l := by
  refine roots_unique h ⟨(row_sizes (-3*l) hl).2.1,?_⟩
  intro x hx
  simp only [Y,Finset.mem_insert,Finset.mem_singleton] at hx
  have e : (x+l)*(x+2*l)*(x-3*l) = 0 := by
    rcases hx with rfl|rfl|rfl <;> ring
  calc
    _ = (x+l)*(x+2*l)*(x-3*l)+11*l^2*(x+l) := by ring
    _ = 0 := by rw [e,show (11:F)=0 by decide]; ring

theorem product_unique (p : Three P u w) (n : Three N v w)
    (h : P ≠ N) : w = 0 := by
  by_contra hw
  have e := ((product_relation p).resolve_left hw).symm.trans
    ((product_relation n).resolve_left hw)
  have t := mul_left_cancel₀ (by decide : (4:F) ≠ 0) e
  have f : ∀ y : F, (y^3)^7 = y := by decide
  have hu : u = v := by rw [← f u,t,f v]
  subst v
  exact h (roots_unique p n)

theorem squares_ne {x y : F} (hy : y ≠ 0) : x^2 ≠ -y^2 := by
  intro e
  have h : (x/y)^2 = -1 := by
    rw [div_pow,e,neg_div,div_self (pow_ne_zero 2 hy)]
  exact (by decide : ∀ z : F, z^2 ≠ -1) _ h

end Reduce

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
