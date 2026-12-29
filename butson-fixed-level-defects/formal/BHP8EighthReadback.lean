module

public import BHP8EighthPrint
public import BHP8PeakPhysical
public import BHP3LevelCross

import BHP8ClockLevel
import Mathlib.LinearAlgebra.Span.Defs

public section

/- The original matrix on each ordered carrier, then the exact common
   gauge on both fields. No limiting comparison enters this file. -/
noncomputable section
namespace BHP8Eighth.Readback
open Butson.EightMoment
open Butson.EightMoment.PeakBridge
open Butson.LinearDephase (anchored)

theorem digits : ∀ i j, table i j =
    Butson.EightGap.Spin.Digits.Six.table i j := by decide

theorem same_base : base = H := by
  apply Matrix.ext
  intro i j
  exact congrArg (fun x : ZMod 8 => positive 8 ^ x.val) (digits i j)

theorem same_power (r : ℕ) : power r = bare r := by
  rw [power,same_base]; rfl

theorem same_clock (q r : ℕ) : attached q r = clock q r := by
  rw [attached,same_power]; rfl

theorem exact_clock {q : ℕ} [NeZero q] (h : 8 ∣ q) (r : ℕ) :
    IsLeast (BHP3Rect.Level.attainable (attached q r)) q := by
  rw [same_clock]
  exact clock_least h r

theorem capacity (r : ℕ) : (N r)^2 = (36 : ℝ)^r := by
  rw [N,← pow_mul,Nat.mul_comm,pow_mul,show (6 : ℝ)^2 = 36 by norm_num]

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]

omit [DecidableEq I] in
theorem full_read (σ : K →+* ℂ) (A : Matrix I I ℂ) :
    fullRank σ A = Module.finrank K (BHP3Rect.Numbered.rows σ A) := by
  have h : rows σ A = (BHP3Rect.Numbered.rows σ A : Set (Matrix I I K)) := rfl
  rw [fullRank,BHPrintedPair.P8.fullRank,h,Submodule.span_eq]

omit [DecidableEq I] in
theorem first_read (σ : K →+* ℂ) (A : Matrix I I ℂ) (o : I) :
    firstRank σ A o = Module.finrank K ↥(BHP3Rect.Numbered.rows σ A ⊓ anchored K o) := by
  let T := BHP3Rect.Numbered.rows σ A ⊓ anchored K o
  have h : atFirst σ A o = (T : Set (Matrix I I K)) := rfl
  change Module.finrank K ↥(Submodule.span K (atFirst σ A o)) = _
  rw [h, Submodule.span_eq]

theorem bare_cut (r : ℕ) :
    bareE r = (2 * 6^r - 1) + firstRank Complex.ofRealHom (power r) (fun _ => 0) ∧
    bareJ r = (2 * 6^r - 1) + firstRank (Rat.castHom ℂ) (power r) (fun _ => 0) := by
  rw [same_power,first_read,first_read]
  exact ⟨(bare_fields r).1.trans (bare_first r).1,(bare_fields r).2.trans (bare_first r).2⟩

theorem attached_cut {q : ℕ} [NeZero q] (h : 8 ∣ q) (r : ℕ) :
    clockE q r = (2 * (6^r*q) - 1) +
      firstRank Complex.ofRealHom (attached q r) ((fun _ => 0),0) ∧
    clockJ q r = (2 * (6^r*q) - 1) +
      firstRank (Rat.castHom ℂ) (attached q r) ((fun _ => 0),0) := by
  rw [same_clock,first_read,first_read]
  exact ⟨(clock_fields h r).1.trans (clock_first h r).1,
         (clock_fields h r).2.trans (clock_first h r).2⟩

end BHP8Eighth.Readback
