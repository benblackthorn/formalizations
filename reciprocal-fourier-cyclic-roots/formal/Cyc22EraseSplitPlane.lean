module

public import Cyc22EraseSplitAlternant

import Mathlib.Algebra.Field.ZMod

public section

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/- Four distinct time holes suffice to isolate all coefficients
   of degree one to three; a free constant at the shared frequency
   is allowed, and may depend on the order of the moment. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Quartic
open scoped BigOperators Classical
open Dyad
open Trace

theorem cubic {Y : Finset F} (size : Y.card = 4) (f : F → F)
    (flat : ∀ y ∈ Y, ∀ z ∈ Y, f y = f z)
    (a b c d : F) (form : ∀ y, f y = a*y^3 + b*y^2 + c*y + d) :
    a=0 ∧ b=0 ∧ c=0 := by
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0<Y.card by linarith only [size])
  have ce := Finset.card_erase_add_one hy
  obtain ⟨p⟩ := triple (show (Y.erase y).card = 3 by linarith only [size,ce])
  have root (z : F) (hz : z ∈ Y.erase y) :
      a*z^2 + (a*y+b)*z + (a*y^2+b*y+c) = 0 := by
    obtain ⟨ne,hz'⟩ := Finset.mem_erase.mp hz
    apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
    calc
      _ = f z - f y := by rw [form,form]; ring
      _ = _ := by rw [flat z hz' y hy,sub_self,mul_zero]
  obtain ⟨p0,p1,p2⟩ := quadratic p.ab p.ac p.bc (root _ p.ha) (root _ p.hb) (root _ p.hc)
  have b0 : b=0 := by simpa [p0] using p1
  exact ⟨p0,b0,by simpa [p0,b0] using p2⟩

/-- Sum of alternating shifted powers over the selected frequencies. -/
@[expose] def order (p : Frame) (P : Finset F) (h : F) (k : ℕ) (y : F) :=
  ∑ j ∈ P, alt p j (fun t => (t + -((j-h)*y))^k)

/-- Moment weighted by a trace coefficient of the alternating expression. -/
@[expose] def part (p : Frame) (P : Finset F) (h : F) (k r : ℕ) :=
  ∑ j ∈ P, (j-h)^r * Trace.delta (alt p j) k

theorem row4 (p : Frame) (P : Finset F) (h y : F) :
    order p P h 4 y = 0*y^3 + 0*y^2 +
      (-4*volume p*rawMoment P h p.m p.n 1)*y + part p P h 4 0 := by
  simp only [zero_mul,zero_add]
  unfold order part rawMoment
  rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [shift4]
  ring

theorem row5 (p : Frame) (P : Finset F) (h y : F) :
    order p P h 5 y = 0*y^3 + (10*volume p*rawMoment P h p.m p.n 2)*y^2 +
      (-5*part p P h 4 1)*y + part p P h 5 0 := by
  simp only [zero_mul,zero_add]
  unfold order part rawMoment
  simp only [Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [shift5]
  ring

theorem row6 (p : Frame) (P : Finset F) (h y : F) :
    order p P h 6 y = (-20*volume p*rawMoment P h p.m p.n 3)*y^3 +
      (15*part p P h 4 2)*y^2 + (-6*part p P h 5 1)*y + part p P h 6 0 := by
  unfold order part rawMoment
  simp only [Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [shift6]
  ring

theorem necessary {Y P : Finset F} (size : Y.card = 4) (p : Frame) (h : F)
    (flat : ∀ k : ℕ, 4 ≤ k → k ≤ 6 → ∀ y ∈ Y, ∀ z ∈ Y, order p P h k y = order p P h k z) :
    rawMoment P h p.m p.n 1 = 0 ∧ rawMoment P h p.m p.n 2 = 0 ∧
    rawMoment P h p.m p.n 3 = 0 := by
  have r1 := (cubic size _ (flat 4 (by decide) (by decide)) _ _ _ _ (row4 p P h)).2.2
  have r2 := (cubic size _ (flat 5 (by decide) (by decide)) _ _ _ _ (row5 p P h)).2.1
  have r3 := (cubic size _ (flat 6 (by decide) (by decide)) _ _ _ _ (row6 p P h)).1
  exact ⟨(mul_eq_zero.mp r1).resolve_left (mul_ne_zero (by decide) (volume_ne p)),
    (mul_eq_zero.mp r2).resolve_left (mul_ne_zero (by decide) (volume_ne p)),
    (mul_eq_zero.mp r3).resolve_left (mul_ne_zero (by decide) (volume_ne p))⟩

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Quartic
end
