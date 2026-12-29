module

public import BHP8ExternalLaw
public import Mathlib.Data.ZMod.Basic

public section

/- An arbitrary tick attached to a non-torsion rotation disappears
   on the q-th power. The restricted orbit is itself nonperiodic. -/
noncomputable section
namespace Butson.EightMoment.Rotation.Circles.Sync.External
open Turn
variable {q : ℕ} [NeZero q] {S : Set (Wide q)} {c t : ℝ}

omit [NeZero q] in
theorem side_power (p : Rules S) (i : Bool) (s : Frame c t) {x : P} {k : ZMod q}
    (a : side i (along s x) k ∈ S) (n : ℕ) :
    side i (along s (orbit x n)) ((n : ZMod q)*k) ∈ S := by
  induction n with
  | zero =>
    rw [orbit,along_one,Nat.cast_zero,zero_mul]
    cases i <;> exact p.one
  | succ n ih =>
    rw [orbit,along_times,Nat.cast_succ,add_mul,one_mul]
    exact combine p i ih a

theorem zero_circle (p : Rules S) (i : Bool) (s : Frame c t) (hc : Continuous s.xyz)
    {x : P} (u : On x) {k : ZMod q} (a : side i (along s x) k ∈ S)
    (inf : ∀ n : ℕ, value x ^ (n+1) ≠ 1) : Whole s (lane S i) := by
  have r := side_power p i s a q
  rw [ZMod.natCast_self,zero_mul] at r
  refine saturate s hc (lane_closed p i) (stays u q) r ?_
  intro n
  rw [value_orbit,← pow_mul]
  have pos := Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne q)) (Nat.succ_pos n)
  have eq : q * (n+1) = q * (n+1) - 1 + 1 := (Nat.sub_add_cancel pos).symm
  rw [eq]
  exact inf _

theorem zero_fourth (p : Rules S) (s : Frame c t) (hc : Continuous s.xyz)
    {x : P} (u : On x) {k : ZMod q} (a : side false (fourth (along s x)) k ∈ S)
    (inf : ∀ n : ℕ, (value x ^ 4) ^ (n+1) ≠ 1) : Whole s (lane S false) := by
  rw [← fourth_along] at a
  refine zero_circle p false s hc (stays u 4) a ?_
  intro n
  rw [value_orbit]
  exact inf n

end Butson.EightMoment.Rotation.Circles.Sync.External
