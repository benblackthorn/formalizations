module

public import Cyc22SevenMoments
public import Cyc22CapWave

/-!
# The extra normalized colour cannot fit the original seven-plus-one support

Take the hole coordinates +1 and −1 in either order. There is no restriction
on the singleton residue y, in particular none requiring y ∈ M.
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- The symmetric colour left over after the two necessary Pascal equations. -/
@[expose] def symmetricColour : Finset F := {2, -2, 3, -3}

/-- Complete the sign vector by +1 at both omitted labels. -/
@[expose] noncomputable def symmetricSign (r : F) : ℂ :=
  if r ∈ symmetricColour then -1 else 1

/-- The literal majority wave in the normalized column coordinate v = z + dr. -/
@[expose] noncomputable def majorityWave (q : C22ProjectiveRoot) (M : Finset F)
    (y z d : F) (c : F → ℂ) (r : F) : ℂ :=
  ∑ x ∈ M, c x * capWave q ((x-y)*(z+d*r))

private noncomputable def observe (q : C22ProjectiveRoot) (u : F) : (F → ℂ) →+ ℂ where
  toFun f := ∑ r : F, f r * capWave q (r*u)
  map_zero' := by simp
  map_add' f g := by simp [add_mul, Finset.sum_add_distrib]

private theorem full_sum (q : C22ProjectiveRoot) (u : F) :
    (∑ r : F, capWave q (r*u)) = (pulse u : ℂ) := by
  by_cases hu : u = 0
  · subst u
    simp [capWave_zero, pulse, show Fintype.card F = 11 from ZMod.card 11]
  · rw [capWave_sum q hu, pulse, ite_eq_right hu, Int.cast_zero]

private theorem completed (q : C22ProjectiveRoot) (u : F) :
    observe q u symmetricSign = signedPrice (capWave q) u := by
  have hf : Finset.univ.filter (fun r : F => r ∈ symmetricColour) = symmetricColour := by
    ext i
    simp
  change (∑ r : F, symmetricSign r * capWave q (r*u)) = _
  calc
    _ = ∑ r : F, (capWave q (r*u) -
        if r ∈ symmetricColour then 2 * capWave q (r*u) else 0) := by
      apply Finset.sum_congr rfl
      intro r _
      by_cases hr : r ∈ symmetricColour
      · simp only [symmetricSign, ite_eq_left hr]
        ring
      · simp only [symmetricSign, ite_eq_right hr, one_mul, sub_zero]
    _ = (pulse u : ℂ) - 2 * ∑ r ∈ symmetricColour, capWave q (r*u) := by
      rw [Finset.sum_sub_distrib, full_sum, ← Finset.sum_filter, hf, Finset.mul_sum]
    _ = _ := by
      have h₂ : (2 : F) ∉ ({-2, 3, -3} : Finset F) := by decide
      have h₂' : (-2 : F) ∉ ({3, -3} : Finset F) := by decide
      have h₃ : (3 : F) ∉ ({-3} : Finset F) := by decide
      rw [symmetricColour, Finset.sum_insert h₂, Finset.sum_insert h₂',
        Finset.sum_insert h₃, Finset.sum_singleton, neg_mul, neg_mul, signedPrice]
      ring

private theorem omitted_zero (q : C22ProjectiveRoot) (M : Finset F)
    (y z d : F) (hd : d ≠ 0) (c : F → ℂ) (t : F) (ht : t ∉ M) :
    observe q (d*(y-t)) (majorityWave q M y z d c) = 0 := by
  change (∑ r : F, majorityWave q M y z d c r * capWave q (r*(d*(y-t)))) = 0
  simp only [majorityWave, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro x hx
  have hxt : x ≠ t := by intro e; exact ht (e ▸ hx)
  have hne : d*(x-t) ≠ 0 := mul_ne_zero hd (sub_ne_zero.mpr hxt)
  calc
    _ = ∑ r : F, (c x * capWave q ((x-y)*z)) * capWave q (r*(d*(x-t))) := by
      apply Finset.sum_congr rfl
      intro r _
      have e : (x-y)*(z+d*r) + r*(d*(y-t)) = (x-y)*z + r*(d*(x-t)) := by ring
      rw [mul_assoc, ← capWave_add, e, capWave_add, ← mul_assoc]
    _ = 0 := by rw [← Finset.mul_sum, capWave_sum q hne, mul_zero]

/-- A point mass with complex amplitude at a specified site. -/
@[expose] noncomputable def point (t : F) (a : ℂ) (r : F) : ℂ := if r = t then a else 0

private theorem observe_point (q : C22ProjectiveRoot) (u t : F) (a : ℂ) :
    observe q u (point t a) = a * capWave q (t*u) := by
  change (∑ r : F, point t a r * capWave q (r*u)) = _
  rw [Finset.sum_eq_single t]
  · simp [point]
  · intro r _ hr
    simp [point, hr]
  · simp

private theorem fill (f : F → ℂ) (h : ∀ r : F, r ≠ 1 → r ≠ -1 → f r = symmetricSign r) :
    symmetricSign = f + point 1 (symmetricSign 1 - f 1) +
      point (-1) (symmetricSign (-1) - f (-1)) := by
  funext r
  simp only [Pi.add_apply, point]
  by_cases hr : r = 1
  · subst r
    rw [ite_eq_left rfl, ite_eq_right (show (1 : F) ≠ -1 by decide)]
    ring
  by_cases hs : r = -1
  · subst r
    rw [ite_eq_right (show (-1 : F) ≠ 1 by decide), ite_eq_left rfl]
    ring
  rw [ite_eq_right hr, ite_eq_right hs, add_zero, add_zero, h r hr hs]

/-- No seven-term majority wave can agree on all nine surviving physical residues. -/
theorem symmetric_fit_impossible (q : C22ProjectiveRoot) (M : Finset F) (hM : M.card = 7)
    (y z d : F) (hd : d ≠ 0) (c : F → ℂ)
    (h : ∀ r : F, r ≠ 1 → r ≠ -1 → majorityWave q M y z d c r = symmetricSign r) :
    False := by
  let f := majorityWave q M y z d c
  apply two_holes_impossible q M hM y d hd (symmetricSign 1 - f 1)
    (symmetricSign (-1) - f (-1))
  intro x hx
  have he : observe q (d*(y-x)) f = 0 := omitted_zero q M y z d hd c x hx
  calc
    _ = observe q (d*(y-x)) symmetricSign := (completed q _).symm
    _ = observe q (d*(y-x))
        (f + point 1 (symmetricSign 1 - f 1) + point (-1) (symmetricSign (-1) - f (-1))) :=
      congrArg (observe q (d*(y-x))) (fill f h)
    _ = _ := by
      rw [map_add, map_add, he, zero_add, observe_point, observe_point, one_mul, neg_one_mul]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne
end
