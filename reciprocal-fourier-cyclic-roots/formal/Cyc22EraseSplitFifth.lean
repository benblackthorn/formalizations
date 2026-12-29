module

public import Cyc22EraseSplitRect

import Mathlib.Algebra.Field.ZMod

public section

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/- The fifth difference also works for intersecting triples.
   We compare their first two elementary symmetric functions
   before using the scalar anisotropy over F_11. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Trace
open scoped BigOperators Classical
open Dyad

variable {S Y : Finset F}

private theorem first_two (p : Triple S) (r : Triple Y) (h : Flat S Y 5) :
    lin p = lin r ∧ (lin p)^2 - quad p - 2 * quad r = 0 := by
  have ab := vanishes (Or.inr (Or.inr rfl)) h p _ _ r.ha r.hb r.ab
  have ac := vanishes (Or.inr (Or.inr rfl)) h p _ _ r.ha r.hc r.ac
  have e : (10:F)*(r.b-r.c)*(lin p-lin r) = 0 := by
    calc
      _ = sec 5 p r.a r.b - sec 5 p r.a r.c := by
        simp only [sec,lin]
        ring
      _ = 0 := by rw [ab,ac,sub_zero]
  have same : lin p = lin r := sub_eq_zero.mp
    ((mul_eq_zero.mp e).resolve_left (mul_ne_zero (by decide) (sub_ne_zero.mpr r.bc)))
  refine ⟨same,?_⟩
  apply mul_left_cancel₀ (show (-5:F) ≠ 0 by decide)
  calc
    _ = sec 5 p r.a r.b := by
      simp only [sec,same]
      unfold quad lin
      ring
    _ = (-5:F) * 0 := by rw [ab,mul_zero]

private theorem distinct (p : Triple S) (h : (lin p)^2 - 3 * quad p = 0) : False := by
  let a := p.a-p.c
  let b := p.b-p.c
  have nz : b ≠ 0 := sub_ne_zero.mpr p.bc
  let r := a/b
  have hr : r*b = a := div_mul_cancel₀ a nz
  have anisotropic : ∀ t : F, t^2 - t + 1 ≠ 0 := by decide
  have bad : (r^2-r+1)*b^2 = 0 := by
    calc
      _ = (r*b)^2 - (r*b)*b + b^2 := by ring
      _ = (lin p)^2 - 3 * quad p := by rw [hr]; simp only [a,b,lin,quad]; ring
      _ = 0 := h
  exact mul_ne_zero (anisotropic r) (pow_ne_zero _ nz) bad

theorem fifth_mixed (p : Triple S) (r : Triple Y) (h : Flat S Y 5) : False := by
  have rev : Flat Y S 5 := by
    intro y hy z hz s hs t ht
    calc
      _ = -rect 5 s t y z := by unfold rect; ring
      _ = 0 := by rw [h s hs t ht y hy z hz,neg_zero]
  obtain ⟨eqn,e⟩ := first_two p r h
  have f := (first_two r p rev).2
  rw [← eqn] at f
  apply distinct p
  calc
    _ = 2*((lin p)^2 - quad r - 2 * quad p) -
        ((lin p)^2 - quad p - 2 * quad r) := by ring
    _ = 0 := by rw [e,f]; ring

theorem force (s₃ : S.card = 3) (y₃ : Y.card = 3)
    {k : ℕ} (low : 2 ≤ k) (high : k ≤ 5) (d : F)
    (h : ∀ s ∈ S, ∀ t ∈ S, ∀ y ∈ Y, ∀ z ∈ Y, d * rect k s t y z = 0) : d = 0 := by
  by_contra nz
  have flat : Flat S Y k := by
    intro s hs t ht y hy z hz
    exact (mul_eq_zero.mp (h s hs t ht y hy z hz)).resolve_left nz
  obtain ⟨p⟩ := triple s₃
  obtain ⟨r⟩ := triple y₃
  by_cases top : k = 5
  · subst k
    exact fifth_mixed p r flat
  · exact low_mixed ⟨low,by exact Nat.le_of_lt_succ (lt_of_le_of_ne high top)⟩ p r flat

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Trace
end
