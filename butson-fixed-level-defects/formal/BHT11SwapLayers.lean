module

public import BHT11SwapComponents
public import BHT11ShiftFrequency

import BHT11ShiftStep
import Mathlib.Algebra.Field.ZMod

public section

attribute [local instance] Butson.ShiftChart.Swap.Graph.All.fivePrime

/-! Translate the exact Graph edges to the flow test. The p slot is
the a-frequency h itself, not h / u, and q is the x-frequency. -/
noncomputable section
open Butson.ShiftChart.Frequency
namespace Butson.ShiftChart.Swap.Graph

/-- The selected field residues are precisely the values of the chosen units. -/
def matchesUnits (U : F → Prop) (S : Set Fˣ) : Prop :=
  ∀ a : F, U a ↔ ∃ u ∈ S, u.val = a

theorem match_single : matchesUnits single {1} := by
  intro a
  change a = 1 ↔ ∃ u ∈ ({1} : Set Fˣ), u.val = a
  constructor
  · intro e
    exact ⟨1, rfl, e.symm⟩
  · rintro ⟨u, hu, rfl⟩
    change u = 1 at hu
    exact congrArg (fun v : Fˣ => v.val) hu

theorem match_all : matchesUnits allUnits Set.univ := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro a
  change a ≠ 0 ↔ ∃ u ∈ (Set.univ : Set Fˣ), u.val = a
  constructor
  · intro ne
    exact ⟨⟨a, a⁻¹, mul_inv_cancel₀ ne, inv_mul_cancel₀ ne⟩, Set.mem_univ _, rfl⟩
  · rintro ⟨u, _, rfl⟩
    exact u.ne_zero

/-- Restrict a state function to a fixed first frequency. -/
@[expose] def cut (f : State → ℂ) (h : F) : VAt 5 := fun s i q => f ⟨s,i,h,q⟩

variable {U : F → Prop} {S : Set Fˣ} {ξ : ℂ}

theorem layers (hz : IsPrimitiveRoot ξ 5) (ok : matchesUnits U S) (f : State → ℂ) :
    f ∈ values U ↔ ∀ h : F, basis hz (cut f h) ∈ sector ξ perm zeroD S h 0 := by
  constructor
  · intro hf h
    apply (zero_iff hz perm S h (cut f h)).mpr
    intro u hu s i t
    let j := i + u.inv * h
    have mv : u.val * (j - i) = h := by
      have sub : j - i = u.inv * h := by unfold j; ring
      rw [sub, ← mul_assoc, u.val_inv, one_mul]
    have e := hf ((ok u.val).mpr ⟨u, hu, rfl⟩) s i t j
    change f ⟨s,i,u.val * (j-i),u.val * (perm i t - perm i s)⟩ =
      f ⟨t,j,u.val * (j-i),u.val * (perm j t - perm j s)⟩ at e
    rw [mv] at e
    exact e
  · intro hf a ha s i t j
    obtain ⟨u, hu, rfl⟩ := (ok a).mp ha
    let h := u.val * (j-i)
    have mv : i + u.inv * h = j := by
      unfold h
      rw [← mul_assoc, u.inv_val, one_mul]
      ring
    have e := (zero_iff hz perm S h (cut f h)).mp (hf h) u hu s i t
    rw [mv] at e
    exact e

end Butson.ShiftChart.Swap.Graph
end
