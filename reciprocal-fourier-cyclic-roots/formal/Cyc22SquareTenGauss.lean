module

public import Cyc22SquareTenDelete
public import Cyc22EraseFourTransform
public import Cyc22EraseFourDirections

public section

open RF.CyclicRootRoles.At22 renaming G → Site22

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

namespace Grading

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Regular

open Cyc22.LengthInterface

namespace Singleton

open Lag.Five

namespace Decade
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Sound

open Legendre.Kary.Signed.C22PrimeNewton renaming F → Z

/-- The physical columns are (k,t) at positive chi and (!k,t) at negative chi.
The missing key is zero. -/
@[expose] def splitZero : Frame.LayerPair := ({0,2,6,7,8,10},{2,6,7,8,10})

theorem center_bits (k b : Bool) (t : Z) :
    Split.tag b t ∈ Frame.put k splitZero ↔
      (t ≠ 0 ∧ Chi.chi t = if b = k then 1 else -1) := by
  erw [← Split.in_layer,Frame.read_bit]
  have a : ∀ x : Frame.K, x ∈ splitZero.1ᶜ ↔ Frame.fld x ≠ 0 ∧ Chi.chi (Frame.fld x) = 1 := by
    simp only [splitZero, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton]
    decide
  have d : ∀ x : Frame.K, x ∈ splitZero.2 ↔ Frame.fld x ≠ 0 ∧ Chi.chi (Frame.fld x) = -1 := by
    simp only [splitZero, Finset.mem_insert, Finset.mem_singleton]
    decide
  by_cases h : b = k
  · simp only [ite_eq_left h]
    exact a t
  · simp only [ite_eq_right h]
    exact d t

/-- Recover the majority amplitudes by the original back transform. -/
@[expose] noncomputable def large (q : ℂ) (w : Frame.MapKey) (z : Z → ℂ) (c : ℂ) (h : Z) :=
  c * tau q w - backX q w z h

/-- Eleven times the input value at the given residue. -/
@[expose] noncomputable def little (z : Z → ℂ) (y : Z) := 11 * z y

variable {q : ℂ}

theorem balance (hq : IsPrimitiveRoot q 22) (w : Frame.MapKey) (z : Z → ℂ)
    (c : ℂ) {i : Z} (hi : i ≠ 0) :
    ft q w (large q w z c) i = -(X i * ft q w (little z) i) := by
  have zero : (∑ t : Z, wave q w (i*t)) = 0 := by
    simpa only [mul_comm i,ite_eq_right hi] using orth hq w i
  have s : ft q w (little z) i = 11 * ft q w z i := by
    simp only [ft,little,mul_assoc,Finset.mul_sum]
  have a : ft q w (large q w z c) i =
      c * tau q w * (∑ t : Z, wave q w (i*t)) - ft q w (backX q w z) i := by
    simp only [ft,large,sub_mul,Finset.sum_sub_distrib,Finset.mul_sum,mul_assoc]
  rw [a,zero,mul_zero,backX,ft_back hq,s]
  ring

/-- Grid pulse assembled from large and small lines with the specified frame. -/
@[expose] noncomputable def pulse (q : ℂ) (r k : Bool) (w : Frame.MapKey)
    (z : Z → ℂ) (c : ℂ) := ThirtyOne.Sound.rows r k w (large q w z c) (little z)

theorem kills (hq : IsPrimitiveRoot q 22) (r k : Bool) (w : Frame.MapKey)
    (z : Z → ℂ) (c : ℂ) (j : Site22) (hj : j ∈ Frame.put k splitZero) :
    atRow q (pulse q r k w z c) j = 0 := by
  rcases positions k j with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · obtain ⟨ne,s⟩ := (center_bits k k i).mp hj
    rw [ite_eq_left rfl] at s
    have c1 : X i = 1 := by simp [X,s]
    erw [pulse,rows_at hq,ite_eq_left rfl,balance hq w z c ne,c1]
    ring
  · have n : (!k) ≠ k := by cases k <;> decide
    obtain ⟨ne,s⟩ := (center_bits k (!k) i).mp hj
    rw [ite_eq_right n] at s
    have c1 : X i = -1 := by simp [X,s]
    erw [pulse,rows_at hq,ite_eq_right n,balance hq w z c ne,c1]
    ring

end Decade

end Singleton

end Regular

end Grading

end Cyc22.Rect
