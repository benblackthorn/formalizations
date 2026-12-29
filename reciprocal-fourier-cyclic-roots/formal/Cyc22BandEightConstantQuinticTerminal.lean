module

import Cyc22SevenGauss
public import Cyc22BandEightConstantLiteralShapeReceiver

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

set_option autoImplicit false

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne (fifth_sign)

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.CentralFold.TripleJets
  renaming changeKey → rowAffine

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
  renaming pull → normalizeRow

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows

open Legendre.Kary.Signed.C22PrimeNewton (primeFact)
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve (opp)
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve.DoubleIndex
  (Pairs)
attribute [local instance] primeFact
attribute [local irreducible] rows

/-- Quintic expression for the final constant-row condition. -/
@[expose] def terminalQuintic (d t : K) : K :=
  t^5 + (d^2-1)*(t^3-2*d*t^2+(7*d^2-5)*t)

/-- Fibre of the terminal quintic over a specified value. -/
@[expose] def terminalFibre (d u : K) : Finset K :=
  Finset.univ.filter fun t => terminalQuintic d t = u

/-- A scalar F₁₁ check of 121 polynomial fibres, not an enumeration of masks. -/
theorem normalized_terminal_fibre :
    ∀ d u : K, 5 ≤ (terminalFibre d u).card →
      (d = 0 ∧ u = 0 ∧ terminalFibre d u = {0,3,-3,6,-6}) ∨
      ((d = 1 ∨ d = -1) ∧ (u = 1 ∨ u = -1) ∧ terminalFibre d u = level 0 u) := by decide

private theorem normalizeRow_inverse (c y t : K) (hy : y ≠ 0) :
    rowAffine c y (normalizeRow c y t) = t := by
  dsimp [normalizeRow,rowAffine]
  field_simp [hy]; ring

theorem normalized_root_of_original_quintic (c y delta e5 z : K) (hy : y ≠ 0)
    (h : (z-c)^5 + (delta^2-y^2) *
      ((z-c)^3 - 2*delta*(z-c)^2 + (7*delta^2-5*y^2)*(z-c)) = e5) :
    terminalQuintic (delta/y) ((z-c)/y) = e5/y^5 := by
  unfold terminalQuintic
  apply mul_left_cancel₀ (pow_ne_zero 5 hy)
  calc
    _ = (z-c)^5 + (delta^2-y^2) *
      ((z-c)^3 - 2*delta*(z-c)^2 + (7*delta^2-5*y^2)*(z-c)) := by
        field_simp [hy]
    _ = _ := by rw [h]; field_simp [hy]

private theorem level_affine_zero (c y s : K) (hy : y ≠ 0) :
    (level 0 s).image (rowAffine c y) = level c (y^5*s) := by
  ext x
  rw [Finset.mem_image, level_iff]
  constructor
  · rintro ⟨t,ht,rfl⟩
    have e : rowAffine c y t-c = y*t := by unfold rowAffine; ring
    have ht' : t^5 = s := by simpa using level_iff.mp ht
    rw [e,mul_pow,ht']
  · intro hx
    let t := normalizeRow c y x
    have hit := normalizeRow_inverse c y x hy
    have e : rowAffine c y t-c = y*t := by unfold rowAffine; ring
    rw [← hit,e,mul_pow] at hx
    exact ⟨t,level_iff.mpr (by simpa using mul_left_cancel₀ (pow_ne_zero _ hy) hx),hit⟩

/-- Original polynomial at the actual majority complement and literal minority
pair imply original rows membership. Determinant-to-polynomial remains separate. -/
theorem original_rows_of_original_quintic {U : Shore} (a : Fin 2)
    (p : Pairs) (c y delta e5 : K) (hy : y ≠ 0)
    (hm : keys U (opp a) = p.val)
    (hp : p.val = {c+delta-y,c+delta+y})
    (hZ : ((keys U a)ᶜ).card = 5)
    (he : ∀ z ∈ (keys U a)ᶜ, (z-c)^5 + (delta^2-y^2) *
        ((z-c)^3 - 2*delta*(z-c)^2 + (7*delta^2-5*y^2)*(z-c)) = e5) :
    U ∈ rows := by
  let Z := (keys U a)ᶜ
  let f := normalizeRow c y
  let Q := Z.image f
  let d := delta/y
  let v := e5/y^5
  have inj : Function.Injective f := by
    intro i j h
    exact (normalizeRow_inverse c y i hy).symm.trans
      ((congrArg (rowAffine c y) h).trans (normalizeRow_inverse c y j hy))
  have hQ : Q.card = 5 := (Finset.card_image_of_injective _ inj).trans hZ
  have sub : Q ⊆ terminalFibre d v := by
    intro t ht
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      normalized_root_of_original_quintic c y delta e5 z hy (he z hz)⟩
  have low : 5 ≤ (terminalFibre d v).card := hQ ▸ Finset.card_le_card sub
  have back : Q.image (rowAffine c y) = Z := by
    change (Z.image f).image (rowAffine c y) = Z
    rw [Finset.image_image]
    have e : rowAffine c y ∘ f = id := funext fun t => normalizeRow_inverse c y t hy
    rw [e,Finset.image_id]
  have deq : delta = y*d := by dsimp [d]; field_simp [hy]
  rcases normalized_terminal_fibre d v low with ⟨d0,_,form⟩ | ⟨dpm,vpm,form⟩
  · have sz : ({0,3,-3,6,-6} : Finset K).card = 5 := by decide
    have hform : Q = {0,3,-3,6,-6} := by
      apply Finset.eq_of_subset_of_card_le
      · simpa only [form] using sub
      · rw [sz,hQ]
    have delta0 : delta = 0 := by rw [deq,d0,mul_zero]
    have u : y/4 ≠ 0 := div_ne_zero hy (by decide)
    apply original_rows_of_affine_A a p c (y/4) u hm
    · rw [hp,delta0,add_zero]
      have h4 : (4 : K) ≠ 0 := by decide
      have left : c-y = rowAffine c (y/4) (-4) := by
        unfold rowAffine
        field_simp [h4]; ring
      have right : c+y = rowAffine c (y/4) 4 := by
        unfold rowAffine
        field_simp [h4]
      rw [left,right]
    · change Z = _
      rw [← back,hform]
      have move : ({0,3,-3,6,-6} : Finset K) =
          ({0,1,-1,2,-2} : Finset K).image (fun t => t/4) := by
        have h4 : (4 : K)⁻¹ = 3 := inv_eq_of_mul_eq_one_right (by decide)
        simp only [div_eq_mul_inv, h4]
        decide
      rw [move,Finset.image_image]
      have e : rowAffine c y ∘ (fun t : K => t/4) = rowAffine c (y/4) := by
        funext t
        dsimp [Function.comp,rowAffine]
        ring
      rw [e]
  · have sz : (level 0 v).card = 5 := level_size 0 vpm
    have hform : Q = level 0 v := by
      apply Finset.eq_of_subset_of_card_le
      · simpa only [form] using sub
      · rw [sz,hQ]
    have zlevel : Z = level c (y^5*v) := by rw [← back,hform,level_affine_zero c y v hy]
    have sign : y^5*v = 1 ∨ y^5*v = -1 := by
      rcases fifth_sign _ hy with h | h <;> rcases vpm with hv | hv <;> rw [h,hv] <;> decide
    rcases dpm with h | h
    · have deltaY : delta = y := by rw [deq,h,mul_one]
      have hpair : p.val = {c,c+2*y} := by
        rw [hp,deltaY,show c+y-y=c by ring, show c+y+y=c+2*y by ring]
      have hne : c ≠ c+2*y := by
        intro e
        have z : (2 : K)*y = 0 := by linear_combination -e
        exact hy ((mul_eq_zero.mp z).resolve_left (by decide))
      exact original_rows_of_centered_P a p c (c+2*y) (y^5*v) hne sign hm hpair zlevel
    · have deltaY : delta = -y := by rw [deq,h,mul_neg_one]
      have hpair : p.val = {c,c-2*y} := by
        rw [hp,deltaY,show c + -y - y = c-2*y by ring, show c + -y + y = c by ring]
        exact Finset.pair_comm _ _
      have hne : c ≠ c-2*y := by
        intro e
        have z : (2 : K)*y = 0 := by linear_combination e
        exact hy ((mul_eq_zero.mp z).resolve_left (by decide))
      exact original_rows_of_centered_P a p c (c-2*y) (y^5*v) hne sign hm hpair zlevel

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows

end
