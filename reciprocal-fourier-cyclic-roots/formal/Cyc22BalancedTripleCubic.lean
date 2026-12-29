module

public import Cyc22BalancedPairMoments

/-!
# The monic cubic on a triple and its two moment recurrences
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Center and coefficients for a depressed cubic relation on the set. -/
structure Cubic (T : Finset F) where
  /-- Center about which the cubic has no quadratic term. -/
  r : F
  /-- Linear coefficient in the translated cubic equation. -/
  a : F
  /-- Common value of the cubic on the selected sites. -/
  b : F
  mean : ∑ x ∈ T, x = 3*r
  root : ∀ x ∈ T, (x-r)^3 + a*(x-r) = b

theorem three_points (T : Finset F) (h : T.card = 3) :
    ∃ x y z : F, T = {x,y,z} ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
  have ha : (T.erase x).card = 2 := by rw [Finset.card_erase_of_mem hx,h]
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < (T.erase x).card by omega)
  have hb : ((T.erase x).erase y).card = 1 := by rw [Finset.card_erase_of_mem hy,ha]
  obtain ⟨z,hz⟩ := Finset.card_eq_one.mp hb
  have hz' : z ∈ (T.erase x).erase y := by rw [hz]; simp
  obtain ⟨hzy,hs⟩ := Finset.mem_erase.mp hz'
  refine ⟨x,y,z,?_,Ne.symm (Finset.mem_erase.mp hy).1,
    Ne.symm (Finset.mem_erase.mp hs).1,Ne.symm hzy⟩
  rw [← hz, Finset.insert_erase hy, Finset.insert_erase hx]

theorem cubic_exists (T : Finset F) (h : T.card = 3) : Nonempty (Cubic T) := by
  obtain ⟨x,y,z,rfl,hxy,hxz,hyz⟩ := three_points T h
  let r := (x+y+z)/3
  have hr : 3*r = x+y+z := by
    unfold r
    rw [mul_comm]
    exact div_mul_cancel₀ _ (by decide)
  let a := (x-r)*(y-r)+(y-r)*(z-r)+(z-r)*(x-r)
  let b := (x-r)*(y-r)*(z-r)
  refine ⟨⟨r,a,b,?_,?_⟩⟩
  · rw [Finset.sum_insert (show x ∉ ({y,z} : Finset F) by simp [hxy,hxz]),
      Finset.sum_insert (show y ∉ ({z} : Finset F) by simp [hyz]),
      Finset.sum_singleton, hr, add_assoc]
  intro u hu
  have he : (x-r)+(y-r)+(z-r) = 0 := by
    calc
      _ = x+y+z - 3*r := by ring
      _ = 0 := by rw [hr,sub_self]
  have hf : (u-r)^3 + a*(u-r) - b =
      (u-x)*(u-y)*(u-z) + ((x-r)+(y-r)+(z-r))*(u-r)^2 := by unfold a b; ring
  apply sub_eq_zero.mp
  rw [hf,he,zero_mul,add_zero]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl <;> simp

theorem Cubic.recurrence {T : Finset F} (p : Cubic T) (A : F → F) (j : ℕ) :
    rowSum T A (j+3) = 3*p.r*rowSum T A (j+2) -
      (3*p.r^2+p.a)*rowSum T A (j+1) + (p.r^3+p.a*p.r+p.b)*rowSum T A j := by
  unfold rowSum
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x hx
  rw [← p.root x hx,pow_add,pow_add,pow_add]
  ring

theorem Cubic.two_steps {T : Finset F} (p : Cubic T) (A : F → F)
    (h₁ : rowSum T A 1 = 0) (h₂ : rowSum T A 2 = 0) :
    rowSum T A 4 = 3*p.r*rowSum T A 3 ∧
    rowSum T A 5 = (6*p.r^2-p.a)*rowSum T A 3 := by
  have e : rowSum T A 4 = 3*p.r*rowSum T A 3 := by
    have hx := p.recurrence A 1
    change rowSum T A 4 = 3*p.r*rowSum T A 3 -
      (3*p.r^2+p.a)*rowSum T A 2 + (p.r^3+p.a*p.r+p.b)*rowSum T A 1 at hx
    simpa only [h₁,h₂,mul_zero,sub_zero,add_zero] using hx
  refine ⟨e,?_⟩
  calc
    _ = 3*p.r*rowSum T A 4 - (3*p.r^2+p.a)*rowSum T A 3 +
        (p.r^3+p.a*p.r+p.b)*rowSum T A 2 := p.recurrence A 2
    _ = _ := by rw [e,h₂]; ring

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift
end
