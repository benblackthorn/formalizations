module

public import BHMainPhysicalLimits
public import BHP2PhysicalSeries
public import Mathlib.RingTheory.RootsOfUnity.Complex

import BHMainPhysicalRanks
import BHMainExceptionalUnits

public section

noncomputable section

namespace BHMain.Physical
open Filter Topology
open BHMain.Plant BHMain.Plant.Fourier
open BHP2Finite.Series (Boards Marks limited ratios family)
open BHT11Levels (attainable exceptional)
open Butson.TensorScale.Literal (pair)
open Butson.SheetMeasure.Physical (Balanced)
open Butson.SheetMeasure.Moments (tensor)

variable {m : ℕ} [NeZero m] {ζ : ℂ}

/-- Mark a word on each axis of a paired power from the chosen family. -/
def snapshot (z : ℂ) (P : Boards m) (a : Marks m) (i r : ℕ) : Frame :=
  frame (tensor r (pair (H (P i) z))) (a i r) (a i r)

theorem attached (P : Boards m) (a : Marks m)
    (law : ∀ i r : ℕ, 0 < r →
      let A := tensor r (pair (H (P i) ζ))
      Balanced A ∧ (∀ j k, A j k ^ m = 1) ∧ IsLeast (attainable A) m)
    (lim : ratios ζ P a) :
    ∃ h r : ℕ → ℕ, (∀ n, n < r n) ∧
      Common m (fun n => snapshot ζ P a (h n) (r n)) ∧
      Tendsto (fun n =>
        let B := (snapshot ζ P a (h n) (r n)).M
        V B / E B) atTop (𝓝 0) := by
  obtain ⟨h,r,pos,whole,cut⟩ := lim
  have common : Common m (fun n => snapshot ζ P a (h n) (r n)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro n
      obtain ⟨step,fullPos,markPos⟩ := pos n
      have pr : 0 < r n := lt_of_le_of_lt (Nat.zero_le n) step
      obtain ⟨hb,_,least⟩ := law (h n) (r n) pr
      have actual := actual_hadamard hb
      refine ⟨⟨actual,least⟩, ?_, ?_⟩
      · simpa only [snapshot, frame, match_E] using fullPos
      · simpa only [snapshot, match_E'] using markPos
    · simpa only [snapshot, frame, match_Q, match_E] using whole
    · simpa only [snapshot, match_Q', match_E'] using cut
  exact ⟨h,r,fun n => (pos n).1,common,velocity_limit common⟩

theorem supplied (hz : IsPrimitiveRoot ζ m)
    (witness : ∃ P : Boards m,
      (∀ n, limited hz (H (P n) ζ) ∧
        ∀ r : ℕ, 0 < r →
          let A := tensor r (pair (H (P n) ζ))
          Balanced A ∧ (∀ i j, A i j ^ m = 1) ∧ IsLeast (attainable A) m) ∧
      ∀ a : Marks m, ratios ζ P a) :
    ∃ P : Boards m, ∀ a : Marks m,
      ∃ h r : ℕ → ℕ, (∀ n, n < r n) ∧
        Common m (fun n => snapshot ζ P a (h n) (r n)) ∧
        Tendsto (fun n =>
          let B := (snapshot ζ P a (h n) (r n)).M
          V B / E B) atTop (𝓝 0) := by
  obtain ⟨P,physical,lim⟩ := witness
  exact ⟨P,fun a => attached P a (fun i => (physical i).2) (lim a)⟩

omit [NeZero m] in
theorem outside (hm : 0 < m) (large : ¬ exceptional m) : Simultaneous m := by
  let : NeZero m := ⟨hm.ne'⟩
  obtain ⟨u,hu,hn⟩ := Exceptional.outside hm large
  have hz := Complex.isPrimitiveRoot_exp m hm.ne'
  have fresh : (u : ZMod m) ≠ 1 := fun e => hu (Units.ext e)
  have other : (u : ZMod m) ≠ -1 := fun e => hn (Units.ext e)
  obtain ⟨P,all⟩ := supplied hz (family hz u.val_inv fresh other)
  let a : Marks m := fun _ _ _ => ((0,zeroV),(0,zeroV))
  obtain ⟨h,r,_,common,_⟩ := all a
  exact one_frame common

end BHMain.Physical
