module

public import Cyc22DigitsLabelCentralFullGrid

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.C2pNewton
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Digits.Center

open C22Incidence
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

open scoped ComplexConjugate
variable {X Y : Keys} {q : C22ProjectiveRoot} {r s : F}

/-- Two-wave cancellation at the hole and proportionality on the chosen rows. -/
abbrev HolePair (q : C22ProjectiveRoot) (r s : F) (X : Keys) (y z : F) : Prop :=
  ∃ b c k : ℂ, ¬(b = 0 ∧ c = 0) ∧ capWave q (r*y) * b + capWave q (r*z) * c = 0 ∧
    ∀ x ∈ X, tone x y * b + tone x z * c = k * capWave q (s*x)

private theorem another (hx : X.card = 3) (x : F) : ∃ t ∈ X, x ≠ t := by
  obtain ⟨t,ht,i,hi,h⟩ := Finset.one_lt_card.mp (show 1 < X.card by omega)
  by_cases he : x = t
  · exact ⟨i,hi,he.symm ▸ h⟩
  · exact ⟨t,ht,he⟩

/-- Centre at the double. The omitted-site grid has identical
columns because a nonzero real difference cannot track the spike. -/
theorem hole_grid_double (hx : X.card = 3) (hy : Y.card = 3) (hs : s ≠ 0)
    (hp : ∀ y ∈ Y, ∀ z ∈ Y, y ≠ z → HolePair q 0 s X y z) : False := by
  apply no_flat_columns hx hy
  intro y hy' z hz x hX
  by_cases h : y = z
  · rw [h]
  obtain ⟨t,ht,hxt⟩ := another hx x
  obtain ⟨b,c,k,hn,hb,he⟩ := hp y hy' z hz h
  rw [zero_mul,zero_mul,capWave_zero,one_mul,one_mul] at hb
  have hc := eq_neg_of_add_eq_zero_right hb
  have hne : b ≠ 0 := fun h0 => hn ⟨h0,by rw [hc,h0,neg_zero]⟩
  have h₀ (w : F) (hw : w ∈ X) :
      (tone w y-tone w z)*b = k * capWave q (s*w) := by
    rw [← he w hw,hc,mul_neg,sub_mul,sub_eq_add_neg]
  apply sub_eq_zero.mp
  have hst : s*t ≠ s*x := fun he => hxt.symm (mul_left_cancel₀ hs he)
  apply phase_compare q hst (b := tone t y - tone t z)
    (by simp only [tone,map_sub,real_sign]) (by simp only [tone,map_sub,real_sign])
  apply mul_right_cancel₀ hne
  rw [mul_right_comm _ _ b,mul_right_comm (tone t y - tone t z) _ b,h₀ x hX,h₀ t ht]
  ring

/-- Centre at the hole. Differences of omitted-site equations
and the true double equation now force all rows identical. -/
theorem hole_grid_hole (hx : X.card = 3) (hy : Y.card = 3) (hr : r ≠ 0)
    (hp : ∀ y ∈ Y, ∀ z ∈ Y, y ≠ z → HolePair q r 0 X y z) : False := by
  apply no_flat hx hy
  intro x hX t ht y hY
  obtain ⟨z,hz,hyz⟩ := another hy y
  obtain ⟨b,c,k,hn,hb,he⟩ := hp y hY z hz hyz
  have hz' : (tone x y-tone t y)*b + (tone x z-tone t z)*c = 0 := by
    rw [sub_mul,sub_mul,sub_add_sub_comm,he x hX,he t ht,zero_mul,zero_mul,sub_self]
  have e := eliminate hn hz' hb
  apply sub_eq_zero.mp
  have hrz : r*z ≠ r*y := fun h => hyz.symm (mul_left_cancel₀ hr h)
  exact phase_compare q hrz (by simp only [tone,map_sub,real_sign])
    (by simp only [tone,map_sub,real_sign]) e

end C22Digits.Center

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
