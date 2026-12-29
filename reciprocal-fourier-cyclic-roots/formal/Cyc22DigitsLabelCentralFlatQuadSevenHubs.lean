module

public import Cyc22DigitsLabelCentralFlatQuadSevenRedemption

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (Sides sides cover)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Seven

namespace Sixth

variable {q : C22ProjectiveRoot} {Y T D J : Keys} {A B : Signal} {p : Masks}
  {b c : Bool} {U V : Shore}

open Unwind

variable {a d x w u v : F} {s t : Seat} {S : Finset Seat}

/-- The three normalized negative singleton sets. -/
abbrev hub : Fin 3 → Keys := ![{1,10},{0,1,10},{1,2,8}]

/-- Representation as a nondegenerate affine image of one of the three hubs. -/
abbrev onHub (N : Keys) :=
  ∃ (i : Fin 3) (w d : F), d ≠ 0 ∧ changeKeys w d (hub i) = N

theorem pair_hub (h : Y.card = 2) : onHub Y := by
  obtain ⟨u,v,hu,rfl⟩ := Finset.card_eq_two.mp h
  have hx : (6:F)+6 = 1 := by decide
  have h₀ : changeKey (6*(u+v)) (6*(u-v)) 1 = u := by
    calc
      _ = (6+6)*u := by unfold changeKey; ring
      _ = _ := by rw [hx,one_mul]
  have h₁ : changeKey (6*(u+v)) (6*(u-v)) 10 = v := by
    rw [show (10:F) = -1 by decide]
    calc
      _ = (6+6)*v := by unfold changeKey; ring
      _ = _ := by rw [hx,one_mul]
  refine ⟨0,6*(u+v),6*(u-v),mul_ne_zero (by decide) (sub_ne_zero.mpr hu),?_⟩
  rw [show hub 0 = {1,10} by rfl,changeKeys,Finset.image_insert,Finset.image_singleton,h₀,h₁]

/-- Normalize an ordered pair inside one of the two triple
types to 0,1. The last two entries are points, not slopes. -/
abbrev pivot : Fin 9 → Fin 3 × F × F :=
  ![(1,0,1),(1,1,0),(1,1,10),
    (2,1,2),(2,1,8),(2,2,1),(2,2,8),(2,8,1),(2,8,2)]

/-- Difference of the two counts recorded at a pivot. -/
abbrev points (k : Fin 9) := (pivot k).2.2 - (pivot k).2.1

theorem three_options : ∀ z : F, z ≠ 0 → z ≠ 1 →
    ∃ k : Fin 9, points k ≠ 0 ∧
      unplace (pivot k).2.1 (points k) (hub (pivot k).1) = {0,1,z} := by decide +kernel

theorem triple_hub (h : Y.card = 3) : onHub Y := by
  obtain ⟨u,v,t,hu,hv,ht,rfl⟩ := Finset.card_eq_three.mp h
  have hd : v-u ≠ 0 := sub_ne_zero.mpr hu.symm
  let z := (v-u)⁻¹*(t-u)
  have hw : changeKey u (v-u) z = t := by
    rw [changeKey,show (v-u)*z = t-u by
      rw [show z = (v-u)⁻¹*(t-u) from rfl,← mul_assoc,mul_inv_cancel₀ hd,one_mul]]
    ring
  have h0 : z ≠ 0 := fun e => hv (by simpa [changeKey,e] using hw)
  have hunit : changeKey u (v-u) 1 = v := by unfold changeKey; ring
  have h1 : z ≠ 1 := fun he => ht (hunit.symm.trans (he ▸ hw))
  obtain ⟨k,hk,hp⟩ := three_options z h0 h1
  refine ⟨(pivot k).1,u+(v-u)*(-((points k)⁻¹*(pivot k).2.1)),
    (v-u)*(points k)⁻¹,mul_ne_zero hd (inv_ne_zero hk),?_⟩
  rw [← compose_keys]
  change changeKeys u (v-u) (unplace _ _ _) = _
  rw [hp,changeKeys,Finset.image_insert,Finset.image_insert,Finset.image_singleton,hw]
  rw [hunit,show changeKey u (v-u) 0 = u by simp [changeKey]]

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
