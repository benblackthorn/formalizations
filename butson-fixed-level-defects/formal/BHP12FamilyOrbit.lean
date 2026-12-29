module

public import BHP12FamilyAction
public import BHP12OrdinarySizes
public import BHP12TraceOrbit
public import BHP12CoupledFive
public import BHT1LetterRanks

public section

/- The two Burnside sums are on images of actual words, with the
   empty word allowed. Not one independently chosen word per slot. -/
noncomputable section

namespace Butson.DirectionLaw.Optimizer.Monomial.FamilyRates
open Modes.Quintic
open Butson.DirectionLaw.Exceptional (Slot)
open Butson.DirectionLaw.Exceptional.PowerTrace (burnside Traces)
open Butson.TensorScale.Literal.Bridge (holding)
local notation "Z" => (ZMod 5)
/-- Transformations produced by nonnegative powers of the identity-twist permutation. -/
@[expose] def oneSet (π : Family 5) : Set (Slot → Slot) := powers π
/-- Transformations produced by arbitrary words in the four unit twists. -/
@[expose] def allSet (π : Family 5) : Set (Slot → Slot) := image π

theorem one_id (π : Family 5) : id ∈ oneSet π := ⟨0,rfl⟩
theorem all_id (π : Family 5) : id ∈ allSet π := ⟨[],rfl⟩

private theorem power_step (π : Family 5) (n : ℕ) :
    (turn π)^[n+1] = action π 1 ∘ (turn π)^[n] := by
  erw [← repeated π (n+1), ← repeated π n, action_forward]
  change act π (physicalUnit ⟨1,by decide⟩) ∘ word π (ones n) =
    act π 1 ∘ word π (ones n)
  rw [physicalUnit_one]

theorem one_trace (π : Family 5) :
    Traces (oneSet π) (fun r => Module.finrank ℂ (holding (part π) {1} r)) := by
  apply burnside synth analyse synth_analyse analyse_synth (part π) (action π)
    (physical_action π) ({1} : Set Zˣ) (oneSet π) (one_id π)
  · intro u hu f hf
    have e : u = 1 := hu
    subst u
    obtain ⟨n,rfl⟩ := hf
    exact ⟨n+1,power_step π n⟩
  · intro P start grow f hf
    obtain ⟨n,rfl⟩ := hf
    change P ((turn π)^[n])
    induction n with
    | zero => exact start
    | succ n ih =>
      erw [power_step π n]
      exact grow 1 (by simp) _ ih

theorem all_trace (π : Family 5) :
    Traces (allSet π) (fun r => Module.finrank ℂ (holding (part π) Set.univ r)) := by
  apply burnside synth analyse synth_analyse analyse_synth (part π) (action π)
    (physical_action π) Set.univ (allSet π) (all_id π)
  · intro u _ f hf
    obtain ⟨ws,rfl⟩ := hf
    refine ⟨physicalUnit.symm u :: ws,?_⟩
    rw [action_forward]
    change act π (physicalUnit (physicalUnit.symm u)) ∘ word π ws = act π u ∘ word π ws
    rw [Equiv.apply_symm_apply]
  · intro P start grow f hf
    obtain ⟨ws,rfl⟩ := hf
    induction ws with
    | nil => exact start
    | cons w ws ih =>
      have h := grow (physicalUnit w) (Set.mem_univ _) _ ih
      rw [action_forward] at h
      exact h

end Butson.DirectionLaw.Optimizer.Monomial.FamilyRates
