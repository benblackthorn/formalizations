module

public import Order25GapPairCharpoly
import Mathlib.Algebra.Field.ZMod

public section

/- An alternating ten-cycle of the full ordered 625-cell operator at the zero-phase mate. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Pulse

open LegendrePairs.Order25.Lines (tone_zero)
open Spectral (Grid action unroll applied kernel)

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

/-- Alternating field values on the ten-cycle through row 2 with increments 1 and 2. -/
def point (s k r : F) : F :=
  let d := port k (port k s+r)-s
  let n := k-4
  if s-n*d=2 then
    (if n=1 ∨ n=3 then (-1:F) else 1) *
      (if d=1 then 1 else if d=2 then -1 else 0)
  else 0

/-- One primary step reverses the sign of the selected cycle value. -/
def rolls (s k r : F) : Prop :=
  let t := port k (port k s+r)
  point t (k+1) (port (k+1) t-port (k+1) s) = -point s k r

private theorem rolls₀ : ∀ k r : F, rolls 0 k r := by unfold rolls; decide
private theorem rolls₁ : ∀ k r : F, rolls 1 k r := by unfold rolls; decide
private theorem rolls₂ : ∀ k r : F, rolls 2 k r := by unfold rolls; decide
private theorem rolls₃ : ∀ k r : F, rolls 3 k r := by unfold rolls; decide
private theorem rolls₄ : ∀ k r : F, rolls 4 k r := by unfold rolls; decide

theorem roll (s k r : F) : rolls s k r := by
  rcases (show ∀ v : F, v=0 ∨ v=1 ∨ v=2 ∨ v=3 ∨ v=4 by decide) s with
    e|e|e|e|e
  · subst s; exact rolls₀ k r
  · subst s; exact rolls₁ k r
  · subst s; exact rolls₂ k r
  · subst s; exact rolls₃ k r
  · subst s; exact rolls₄ k r

/-- Lift 1 and −1 to their complex signs and send the remaining residues to zero. -/
def sign (d : F) : ℂ :=
  (if d=1 then 1 else 0) - (if -d=1 then 1 else 0)

theorem odd (d : F) : sign (-d) = -sign d := by
  unfold sign
  rw [neg_neg]
  ring

/-- An alternating mode supported on one ten-cycle at first frequency one. -/
def x : Modes := fun a w => if w.1=1 then sign (point a.1 a.2 w.2) else 0

theorem nonzero : x ≠ 0 := by
  have one : x (2,4) (1,2) = 1 := by
    change sign (point 2 4 2) = 1
    rw [show point 2 4 2=1 by decide]
    unfold sign
    rw [ite_eq_left rfl,ite_eq_right (by decide : -(1:F) ≠ 1),sub_zero]
  intro h
  rw [h] at one
  exact zero_ne_one one

theorem alternates : packed false 1 x = -x := by
  funext a w
  rcases a with ⟨s,k⟩
  rcases w with ⟨p,r⟩
  let t := port k (port k s+r)
  have nextKey : dest 1 (s,k) (p,r) = (t,k+p) := by simp [dest,t]
  have freq : inFreq 1 (s,k) (t,k+p) =
      (p,port (k+p) t - port (k+p) s) := by simp [inFreq]
  change packed false 1 x (s,k) (p,r) = -x (s,k) (p,r)
  simp only [packed,nextKey,freq,show tilt false=0 by rfl,mul_zero,
    zero_mul,neg_zero,tone_zero,one_mul,x]
  by_cases hp : p=1
  · subst p
    have step : point t (k+1) (port (k+1) t-port (k+1) s) = -point s k r :=
      roll s k r
    simp only [ite_true,step,odd]
  · simp only [ite_eq_right hp,neg_zero]

/-- The corresponding eigenvector of eigenvalue −1 in entry coordinates. -/
def vector : Grid → ℂ := unroll.symm (frame x)

theorem live : vector ≠ 0 := by
  intro h
  have f : frame x = 0 := by
    have e := congrArg unroll h
    rw [vector,unroll.apply_symm_apply,map_zero] at e
    exact e
  exact nonzero (frame.injective (f.trans (map_zero frame).symm))

theorem eigen : action (kernel false 1) vector = -vector := by
  apply unroll.injective
  rw [applied,map_neg]
  have f : unroll vector = frame x := unroll.apply_symm_apply _
  rw [f]
  change actOn (board false 1) (unpack x) = -frame x
  rw [all_input false 1 one_ne_zero,alternates]
  exact map_neg frame x

end LegendrePairs.Order25.FifthCensus.GapPair.Pulse
end
