module

public import Cyc22EraseSplitCenter

import Mathlib.Algebra.Field.ZMod

public section

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/- Genuine three-site alternant. The frequency rows are m,n,j,
   with the two actual missing keys FIRST; the positive time keys
   are in the order a,b,c. No scalar normalization is built in. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Quartic
open scoped BigOperators Classical
open Dyad
open Trace

/-- Three distinct evaluation positions and two distinct frequency positions. -/
structure Frame where
  /-- First evaluation position in the quartic frame. -/
  a : F
  /-- Second evaluation position in the quartic frame. -/
  b : F
  /-- Third evaluation position in the quartic frame. -/
  c : F
  /-- First distinguished frequency of the quartic frame. -/
  m : F
  /-- Second distinguished frequency of the quartic frame. -/
  n : F
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  mn : m ≠ n

/-- Alternating sum over all six assignments of the three evaluation positions. -/
@[expose] def alt {R : Type} [AddCommGroup R] (p : Frame) (j : F) (f : F → R) : R :=
  ((f (p.m*p.a + p.n*p.b + j*p.c) - f (p.m*p.b + p.n*p.a + j*p.c)) -
   (f (p.m*p.a + p.n*p.c + j*p.b) - f (p.m*p.c + p.n*p.a + j*p.b))) -
   (f (p.m*p.c + p.n*p.b + j*p.a) - f (p.m*p.b + p.n*p.c + j*p.a))

/-- Scaled Vandermonde product of the three positions times the frequency difference. -/
@[expose] def volume (p : Frame) :=
  3 * (p.n-p.m) * (p.b-p.a) * (p.c-p.a) * (p.c-p.b)

theorem volume_ne (p : Frame) : volume p ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide)
    (sub_ne_zero.mpr (Ne.symm p.mn))) (sub_ne_zero.mpr (Ne.symm p.ab)))
      (sub_ne_zero.mpr (Ne.symm p.ac))) (sub_ne_zero.mpr (Ne.symm p.bc))

theorem alt_linear (p : Frame) (j : F) : LinearPrice (alt p j) := by
  intro u v f g
  unfold alt
  ring

theorem first_alt (p : Frame) (j : F) :
    Trace.delta (alt p j) 0 = 0 ∧ Trace.delta (alt p j) 1 = 0 ∧ Trace.delta (alt p j) 2 = 0 ∧
    Trace.delta (alt p j) 3 = volume p * (j-p.m) * (j-p.n) := by
  refine ⟨?_,?_,?_,?_⟩ <;> simp only [Trace.delta,alt,volume] <;> ring

variable {L : (F → F) → F}

private theorem cons (linL : LinearPrice L) (a : F) (k : ℕ) (f : F → F) :
    L (fun t => a*t^k+f t) = a*Trace.delta L k + L f := by
  simpa only [one_mul,Trace.delta] using linL a 1 (fun t => t^k) f

private theorem nil (linL : LinearPrice L) (z0 : Trace.delta L 0 = 0) (a : F) :
    L (fun _ => a) = 0 := by
  have e := linL a 0 (fun t => t^0) (fun t => t^0)
  unfold Trace.delta at z0
  rw [z0] at e
  simpa using e

theorem shift4 (p : Frame) (j u : F) :
    alt p j (fun t => (t+u)^4) =
    Trace.delta (alt p j) 4 + 4*u*(volume p*(j-p.m)*(j-p.n)) := by
  obtain ⟨z0,z1,z2,z3⟩ := first_alt p j
  have e : (fun t : F => (t+u)^4) = (fun t =>
      1*t^4 + (4*u*t^3 + (6*u^2*t^2 + (4*u^3*t^1 + u^4)))) := by funext t; ring
  rw [e]
  simp only [cons (alt_linear p j),nil (alt_linear p j) z0,z1,z2,z3]
  ring

theorem shift5 (p : Frame) (j u : F) :
    alt p j (fun t => (t+u)^5) =
    Trace.delta (alt p j) 5 + 5*u*Trace.delta (alt p j) 4 + 10*u^2*(volume p*(j-p.m)*(j-p.n)) := by
  obtain ⟨z0,z1,z2,z3⟩ := first_alt p j
  have e : (fun t : F => (t+u)^5) = (fun t =>
      1*t^5 + (5*u*t^4 + (10*u^2*t^3 + (10*u^3*t^2 + (5*u^4*t^1 + u^5))))) := by
    funext t
    ring
  rw [e]
  simp only [cons (alt_linear p j),nil (alt_linear p j) z0,z1,z2,z3]
  ring

theorem shift6 (p : Frame) (j u : F) :
    alt p j (fun t => (t+u)^6) =
    Trace.delta (alt p j) 6 + 6*u*Trace.delta (alt p j) 5 + 15*u^2*Trace.delta (alt p j) 4 +
    20*u^3*(volume p*(j-p.m)*(j-p.n)) := by
  obtain ⟨z0,z1,z2,z3⟩ := first_alt p j
  have e : (fun t : F => (t+u)^6) = (fun t =>
      1*t^6 + (6*u*t^5 + (15*u^2*t^4 + (20*u^3*t^3 + (15*u^4*t^2 +
        (6*u^5*t^1 + u^6)))))) := by funext t; ring
  rw [e]
  simp only [cons (alt_linear p j),nil (alt_linear p j) z0,z1,z2,z3]
  ring

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Quartic
end
