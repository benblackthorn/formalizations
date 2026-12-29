module

public import Cyc22CapWave
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Vector of three entries over the given type. -/
abbrev Vec (R : Type*) := Fin 3 → R
/-- Three ordered labels in the field of residues. -/
abbrev Labels := Vec F
/-- Underlying set of the three labels. -/
abbrev Sites (y : Labels) : Keys := {y 0,y 1,y 2}
/-- Pairwise distinctness of the three label coordinates. -/
abbrev Clean (y : Labels) : Prop := y 0 ≠ y 1 ∧ y 0 ≠ y 2 ∧ y 1 ≠ y 2

theorem pack_three {Y : Keys} (h : Y.card = 3) : ∃ y : Labels, Clean y ∧ Sites y = Y := by
  obtain ⟨a,b,c,ha,hb,hc,rfl⟩ := Finset.card_eq_three.mp h
  exact ⟨![a,b,c],⟨ha,hb,hc⟩,rfl⟩

theorem in_sites (y : Labels) (i : Fin 3) : y i ∈ Sites y := by
  fin_cases i <;> simp [Sites]

theorem three_keys {y : Labels} (h : Clean y) : (Sites y).card = 3 := by
  simp [Sites,h.1,h.2.1,h.2.2]

theorem three_sum {y : Labels} (h : Clean y) {R : Type*} [AddCommMonoid R] (f : F → R) :
    (∑ x ∈ Sites y, f x) = f (y 0) + (f (y 1) + f (y 2)) := by
  rw [Sites,Finset.sum_insert,Finset.sum_pair h.2.2]
  simp [h.1,h.2.1]

variable {R : Type*} [CommRing R]

/-- Signed scalar triple product. Both vectors on the
intermediate keys must use the same order. -/
@[expose] def br (x y z : Vec R) : R :=
  x 0*(y 1*z 2-y 2*z 1) - x 1*(y 0*z 2-y 2*z 0) + x 2*(y 0*z 1-y 1*z 0)

/-- Coordinatewise bilinear pairing of two triples. -/
@[expose] def act (x b : Vec R) := x 0*b 0 + x 1*b 1 + x 2*b 2

theorem br_rotate (x y z : Vec R) : br y z x = br x y z := by unfold br; ring

theorem br_swap (x y z : Vec R) : br x z y = -br x y z := by unfold br; ring

/-- The omitted residuals annihilate a nonzero minority word. -/
theorem three_zero {x y z b : Vec ℂ} (hb : b ≠ 0)
    (hx : act x b = 0) (hy : act y b = 0) (hz : act z b = 0) : br x y z = 0 := by
  let d : Vec ℂ := ![act x b,act y b,act z b]
  have hd : d = 0 := by
    funext i
    fin_cases i <;> simp [d,hx,hy,hz]
  let r (i : Fin 3) : Vec ℂ := ![x i,y i,z i]
  by_contra hn
  apply hb
  funext i
  apply mul_left_cancel₀ hn
  change br x y z * b i = br x y z * 0
  rw [mul_zero]
  fin_cases i
  · calc
      _ = br d (r 1) (r 2) := by simp [d,r,br,act]; ring
      _ = 0 := by rw [hd]; simp [br]
  · calc
      _ = br (r 0) d (r 2) := by simp [d,r,br,act]; ring
      _ = 0 := by rw [hd]; simp [br]
  · calc
      _ = br (r 0) (r 1) d := by simp [d,r,br,act]; ring
      _ = 0 := by rw [hd]; simp [br]

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
