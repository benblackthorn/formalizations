module

public import ConductorDescent.NineMotion.Middle.Survivors

/-!
# Testing a single profile against the possible masses

The shifted coordinates sum to 53 plus the total of v.
Knowing this total determines the combined size of the four
masks. It also supplies a lower bound on each step.
-/

public section

namespace ConductorDescent.NineMotion.Middle.Panel

open Finset

/-- Possible combined mask size determined by the sum of the shifted coordinates. -/
@[expose] def massOf (x : ℤ) : ℤ :=
  if x = 60 then 18 else if x = 57 then 19 else if x = 54 then 20
  else if x = 50 ∨ x = 49 then 23
  else if 46 ≤ x ∧ x ≤ 48 then 24 else if x = 45 then 25 else 0

/-- Recover the candidate mass from the slopes in t and the digits in u. -/
@[expose] def weightOf (t u : ℕ) :=
  massOf (addUp (fun i => |slope t i| + 2*digit u i) 14)

/-- Every entry in the smaller of two opposite directions is
the step index minus two. -/
@[expose] def viable (t u : ℕ) : Prop :=
  0 < weightOf t u ∧
    ∀ i : Fin 14, 25 ≤ 5 * (digit u i.val : ℤ) + weightOf t u

instance (t u : ℕ) : Decidable (viable t u) := by unfold viable; infer_instance

variable {t u : ℕ} {m : ℤ} {v : Weights}

theorem weight_eq (h : Conditions m v) (hu : Represents v t u) : weightOf t u = m := by
  have he := h.total
  rw [paired,h.at_zero] at he
  rw [weightOf,addUp_sum,← sum_congr (s₁ := range 14) rfl (fun i hi => hu i (mem_range.mp hi))]
  change massOf (∑ i ∈ range 14, shifted v i) = m
  simp only [shifted,evenPart,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,
    Nat.cast_ofNat]
  simp only [inventory,sum_add_distrib] at he
  unfold massOf
  split_ifs <;> omega

theorem viable_of (h : Conditions m v) (hn : Normal v) (he : key v = t)
    (hu : Represents v t u) : viable t u := by
  rw [viable,weight_eq h hu]
  refine ⟨?_,fun i => ?_⟩
  · have := h.total
    unfold inventory at this
    omega
  obtain ⟨hx,hy⟩ := read_pair h hn he hu i.isLt
  have := h.lower (lag i)
  have := h.lower (-lag i)
  omega

end ConductorDescent.NineMotion.Middle.Panel
