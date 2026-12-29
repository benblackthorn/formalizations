module

public import Cyc22PaleyBandSixUpperCubic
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

namespace Reduce

variable {P N : Keys} {A B C D m a b c : F} {f g : Tape}

/-- Coefficient strip of the sum of the two tapes at a fixed level. -/
abbrev plusStrip (f g : Tape) (j : ℕ) : Strip := fun i => f j i + g j i
/-- Coefficient strip of the difference of the two tapes at a fixed level. -/
abbrev minusStrip (f g : Tape) (j : ℕ) : Strip := fun i => f j i - g j i

theorem sides (hp : Three P (A+C) (B+D)) (hn : Three N (A-C) (B-D))
    (h : FourLaw P N m a b c f g) {j : ℕ} (hj : j ≤ 6) :
    let y := plusStrip f g j
    let z := minusStrip f g j
    (y 0+r0 (A+C) (B+D) y = 0 ∧ y 1+r1 (A+C) (B+D) y = 0 ∧
      y 2+r2 (A+C) (B+D) y = 0) ∧
    (z 0+r0 (A-C) (B-D) z = 0 ∧ z 1+r1 (A-C) (B-D) z = 0 ∧
      z 2+r2 (A-C) (B-D) z = 0) := by
  have hf := h.x.far j 10 (by omega)
  have hg := h.y.far j 10 (by omega)
  constructor
  · refine solve _ _ (plusStrip f g j) hp (by rw [plusStrip,hf,hg,zero_add]) ?_
    intro x hx
    simp only [plusStrip,add_mul,Finset.sum_add_distrib]
    exact h.eqs.plus j hj x hx
  · refine solve _ _ (minusStrip f g j) hn (by rw [minusStrip,hf,hg,sub_zero]) ?_
    intro x hx
    simp only [minusStrip,sub_mul,Finset.sum_sub_distrib]
    exact h.eqs.minus j hj x hx

private theorem half {X Y p n : F} (h : X+Y+p = 0) (k : X-Y+n = 0) :
    X = -6*(p+n) ∧ Y = -6*(p-n) := by
  have e : p = -(X+Y) := by
    calc
      _ = X+Y+p-(X+Y) := by ring
      _ = _ := by rw [h,zero_sub]
  have f : n = -(X-Y) := by
    calc
      _ = X-Y+n-(X-Y) := by ring
      _ = _ := by rw [k,zero_sub]
  constructor
  · rw [e,f]
    calc
      _ = (6*2:F)*X := by rw [show (6:F)*2 = 1 by decide,one_mul]
      _ = _ := by ring
  · rw [e,f]
    calc
      _ = (6*2:F)*Y := by rw [show (6:F)*2 = 1 by decide,one_mul]
      _ = _ := by ring

/-- Relations recovering low tape coefficients from the two signed strips. -/
structure Read (A B C D : F) (f g : Tape) (j : ℕ) : Prop where
  f0 : f j 0 = -6*(r0 (A+C) (B+D) (plusStrip f g j)+r0 (A-C) (B-D) (minusStrip f g j))
  f1 : f j 1 = -6*(r1 (A+C) (B+D) (plusStrip f g j)+r1 (A-C) (B-D) (minusStrip f g j))
  f2 : f j 2 = -6*(r2 (A+C) (B+D) (plusStrip f g j)+r2 (A-C) (B-D) (minusStrip f g j))
  g0 : g j 0 = -6*(r0 (A+C) (B+D) (plusStrip f g j)-r0 (A-C) (B-D) (minusStrip f g j))
  g1 : g j 1 = -6*(r1 (A+C) (B+D) (plusStrip f g j)-r1 (A-C) (B-D) (minusStrip f g j))
  obstruction :
    -6*(r2 (A+C) (B+D) (plusStrip f g j)-r2 (A-C) (B-D) (minusStrip f g j))-g j 2 = 0

theorem low (hp : Three P (A+C) (B+D)) (hn : Three N (A-C) (B-D))
    (h : FourLaw P N m a b c f g) (j : ℕ) (hj : j ≤ 6) : Read A B C D f g j := by
  obtain ⟨⟨h₀,h₁,h₂⟩,k₀,k₁,k₂⟩ := sides hp hn h hj
  have a₀ := half (X := f j 0) (Y := g j 0) h₀ k₀
  have a₁ := half (X := f j 1) (Y := g j 1) h₁ k₁
  have a₂ := half (X := f j 2) (Y := g j 2) h₂ k₂
  exact ⟨a₀.1,a₁.1,a₂.1,a₀.2,a₁.2,sub_eq_zero.mpr a₂.2.symm⟩

end Reduce

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
