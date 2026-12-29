module

public import Cyc22DigitsLabelCentralFlatQuadSevenStrip

import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Seven

namespace Exterior

variable {Y T D J : Keys} {q : C22ProjectiveRoot}

theorem single_signed (f : Frame Y T D J) (w : Singular q Y T D J)
    (h : (J \ D).card = 3) (i : Fin 3) :
    (∑ x, strip D J x * ticket Y T D J i x (x^2)) = 0 := by
  have hd := (frame_sizes f).1.trans h
  obtain ⟨a,b,c,ab,ac,bc,e⟩ := Finset.card_eq_three.mp h
  obtain ⟨r,s,u,rs,ru,su,g⟩ := Finset.card_eq_three.mp hd
  have ha : a ∈ J \ D := by rw [e]; simp
  have hb : b ∈ J \ D := by rw [e]; simp
  have hc : c ∈ J \ D := by rw [e]; simp
  apply mul_left_cancel₀ (mul_ne_zero (side3_ne ab ac bc) (side3_ne rs ru su))
  rw [mul_zero,Finset.mul_sum]
  refine Eq.trans ?_ (one_swing f w ha hb hc g i)
  apply Finset.sum_congr rfl
  intro x _
  obtain ⟨p₁,p₂,p₃⟩ := side3_read ab ac bc x
  obtain ⟨t₁,t₂,t₃⟩ := side3_read rs ru su x
  rw [swing, p₃, t₃, p₁, p₂, t₁, t₂]
  simp only [strip,root_product,ticket,e,g]
  ring

theorem double_signed (f : Frame Y T D J) (w : Singular q Y T D J)
    (h : (J \ D).card = 2) (i : Fin 3) :
    (∑ x, ∑ v, strip D J x * strip D J v * (x-v)^2 *
      ticket Y T D J i (x+v) (x^2+v^2)) = 0 := by
  have hd := (frame_sizes f).1.trans h
  obtain ⟨a,b,ab,e⟩ := Finset.card_eq_two.mp h
  obtain ⟨r,s,rs,g⟩ := Finset.card_eq_two.mp hd
  have ha : a ∈ J \ D := by rw [e]; simp
  have hb : b ∈ J \ D := by rw [e]; simp
  apply mul_left_cancel₀ (mul_ne_zero (sub_ne_zero.mpr ab.symm) (sub_ne_zero.mpr rs.symm))
  rw [mul_zero,Finset.mul_sum]
  refine Eq.trans ?_ (two_swing f w ha hb g i)
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  obtain ⟨p₁,p₂,p₃⟩ := side2_read ab x v
  obtain ⟨t₁,t₂,t₃⟩ := side2_read rs x v
  rw [swing, p₃, t₃, p₁, p₂, t₁, t₂]
  simp only [strip,root_product,ticket,e,g]
  ring

end Exterior

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
