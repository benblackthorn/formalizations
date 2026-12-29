module

public import Cyc22DigitsLabelCentralFlatQuadSevenNonzero

import Mathlib.Data.ZMod.Basic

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

namespace Low

variable {Y T D J : Keys} {q : C22ProjectiveRoot} {v : F}

/-- Restricted signed coefficient as a functional on the omitted
node. The ordered discriminant differs by one common sign only. -/
@[expose] def bracket (D J : Keys) (g : F → F) : F :=
  ∑ v ∈ nodes D J, weight (fixed D J) ((nodes D J).erase v) * g v

/-- Four times the second centered sum upon deleting v from
the five-set, written as a polynomial in the omitted label. -/
@[expose] def removed (X : Keys) (v : F) : F :=
  4*(second X - v^2) - (total X - v)^2

/-- The scaled second jet: both four-set factors and the phase
from unequal means. The factor 15 comes from 30/2. -/
@[expose] def quadratic (Y T D J : Keys) (v : F) : F :=
  spread Y * removed J v + spread T * removed D v +
    15*(total T-total Y)^2*(total D-v)^2

/-- The three necessary scalar conditions to be obtained from
the original complex singular relation. No visibility is assumed. -/
structure Jets (q : C22ProjectiveRoot) : Prop where
  leading : Leading q
  linear : ∀ {Y T D J : Keys}, Frame Y T D J → Singular q Y T D J →
    (total T-total Y)*bracket D J id = 0
  square : ∀ {Y T D J : Keys}, Frame Y T D J → Singular q Y T D J →
    bracket D J (quadratic Y T D J) = 0

theorem bracket_one (lead : Leading q) (f : Frame Y T D J) (w : Singular q Y T D J) :
    bracket D J (fun _ => 1) = 0 := by
  have e := (reduced_zero_iff f.d f.j).mpr ((signed_zero_iff f).mp (lead f w))
  simpa only [bracket,mul_one,reduced] using e

theorem root_ne {X : Keys} (h : v ∉ X) : roots X v ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro x hx
  exact sub_ne_zero.mpr (fun he => h (he.symm ▸ hx))

theorem weight_sub_ne {M : Keys} (hs : M ⊆ nodes D J) :
    weight (fixed D J) M ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro x hx
  have hl : x ∉ fixed D J := fun h => (Finset.mem_sdiff.mp h).2 (hs hx)
  exact mul_ne_zero (root_ne hl) (root_ne (Finset.notMem_erase _ _))

theorem opposite {a b : F} (hab : a ≠ b) (hn : nodes D J = {a,b}) (g : F → F) :
    bracket D J g = roots (fixed D J) b * g a + roots (fixed D J) a * g b := by
  have ea : ({a,b} : Keys).erase a = {b} := by
    ext x
    simp only [Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
    grind
  have eb : ({a,b} : Keys).erase b = {a} := by
    ext x
    simp only [Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
    grind
  have ha : a ∉ ({b}:Keys) := by simpa using hab
  simp only [bracket,hn,Finset.sum_insert ha,Finset.sum_singleton,ea,eb,weight_one]

theorem opposite_equal {a b : F} (hab : a ≠ b) (hn : nodes D J = {a,b})
    (hz : bracket D J (fun _ => 1) = 0) {g : F → F} (hg : bracket D J g = 0) :
    g a = g b := by
  rw [opposite hab hn] at hg hz
  simp only [mul_one] at hz
  have hb : b ∈ nodes D J := by rw [hn]; simp
  have he : b ∉ fixed D J := fun h => (Finset.mem_sdiff.mp h).2 hb
  have hm : roots (fixed D J) b * (g a - g b) = 0 := by
    calc
      _ = (roots (fixed D J) b * g a + roots (fixed D J) a * g b)
          - (roots (fixed D J) b + roots (fixed D J) a) * g b := by ring
      _ = 0 := by rw [hg,hz,zero_mul,sub_zero]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left (root_ne he))

theorem two_first (lead : Leading q) (f : Frame Y T D J) (w : Singular q Y T D J)
    (hn : (nodes D J).card = 2) : bracket D J id ≠ 0 := by
  obtain ⟨a,b,hab,e⟩ := Finset.card_eq_two.mp hn
  intro h
  exact hab (opposite_equal hab e (bracket_one lead f w) h)

theorem two_law (jet : Jets q) (f : Frame Y T D J) (w : Singular q Y T D J)
    (hn : (nodes D J).card = 2) :
    total T = total Y ∧
      (2*total J-5*total (nodes D J))*spread Y +
      (2*total D-5*total (nodes D J))*spread T = 0 := by
  have he := sub_eq_zero.mp
    ((mul_eq_zero.mp (jet.linear f w)).resolve_right (two_first jet.leading f w hn))
  refine ⟨he,?_⟩
  obtain ⟨a,b,hab,hp⟩ := Finset.card_eq_two.mp hn
  have h := opposite_equal hab hp (bracket_one jet.leading f w) (jet.square f w)
  have ha : a ∉ ({b}:Keys) := by simpa using hab
  have hs : total (nodes D J) = a+b := by
    rw [hp,total,Finset.sum_insert ha,Finset.sum_singleton]
  apply mul_left_cancel₀ (sub_ne_zero.mpr hab)
  rw [hs,mul_zero]
  calc
    _ = quadratic Y T D J a - quadratic Y T D J b := by
      unfold quadratic removed
      rw [he]
      ring
    _ = 0 := sub_eq_zero.mpr h

end Low

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
