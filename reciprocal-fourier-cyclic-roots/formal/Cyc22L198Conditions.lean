module

public import Cyc22L198Gauge
public import Mathlib.Data.Fintype.BigOperators

public section

namespace RF.CyclicRootRoles.At22.FixChart
open scoped BigOperators Classical
open Cyc22.LengthInterface (roster wave)
open Cyc22.LengthInterface.Erasure.Moving (fwd dual phase away Closure toClosure)
open Cyc22.LengthInterface.Erasure.Moving.Patch
  (Choice Row Poly varAt equation relationIdeal intoBefore rho After intoAfter base)
noncomputable section
variable {k : ↥(roster zeta)} {h w : G → ℂ} (c : Choice zeta k h w)

/-- Graph ideal of the pencil in the selected normalized chart. -/
abbrev graph := graphIdeal (speed c) c.L (.inl c.I)

/-- Equation assigned to each row of the fixed patch system. -/
@[expose] def conditions : Row → Ambient
  | .normalize => position c.L - 1
  | .conormal => reciprocal (.inl c.I) - 1
  | .time i => movingForm (.inl i) * reciprocal (.inl i) -
      gVar * movingWeight (speed c) (.inl i)
  | .freq j => movingForm (.inr j) * reciprocal (.inr j) -
      gVar * movingWeight (speed c) (.inr j)
  | .annihilate i => ∑ j : Mark, MvPolynomial.C (coefficient j i) * reciprocal j

theorem conditions_span : graph c = Ideal.span (Set.range (conditions c)) := by
  unfold graph graphIdeal
  apply congrArg Ideal.span
  apply Set.ext
  intro p
  constructor
  · intro hp
    rcases hp with h₁ | h₂ | ⟨l, he⟩ | ⟨i, he⟩
    · exact ⟨.normalize, h₁.symm⟩
    · exact ⟨.conormal, h₂.symm⟩
    · cases l with
      | inl a => exact ⟨.time a, he.symm⟩
      | inr j => exact ⟨.freq j, he.symm⟩
    · exact ⟨.annihilate i, he.symm⟩
  rintro ⟨r, rfl⟩
  cases r with
  | normalize => exact Or.inl rfl
  | conormal => exact Or.inr (Or.inl rfl)
  | time i => exact Or.inr (Or.inr (Or.inl ⟨.inl i, rfl⟩))
  | freq j => exact Or.inr (Or.inr (Or.inl ⟨.inr j, rfl⟩))
  | annihilate i => exact Or.inr (Or.inr (Or.inr ⟨i, rfl⟩))

theorem position_read (a : G) : movingForm (.inl a) = position a := by
  unfold movingForm
  rw [Finset.sum_eq_single a]
  · simp [coefficient]
  · intro i _ hi
    simp [coefficient, Ne.symm hi]
  · simp

theorem dual_read (i : G) :
    conditions c (.annihilate i) =
      reciprocal (.inl i) + dual zeta (fun j => reciprocal (.inr j)) i := by
  have t :
      (∑ a : G, MvPolynomial.C (coefficient (.inl a) i) * reciprocal (.inl a)) =
        reciprocal (.inl i) := by
    rw [Finset.sum_eq_single i]
    · simp [coefficient]
    · intro a _ ha
      simp [coefficient, ha]
    · simp
  rw [conditions, Fintype.sum_sum_type, t]; rfl

theorem speed_time (i : G) : movingWeight (speed c) (.inl i) =
    -(1 + epsVar * algebraMap ℂ Ambient (c.μ i)) := by
  change algebraMap ℂ Ambient (-1) + epsVar * algebraMap ℂ Ambient (-c.μ i) = _
  rw [map_neg, map_one, map_neg, mul_neg, neg_add_rev, add_comm]

theorem speed_frequency (j : G) : movingWeight (speed c) (.inr j) =
    -(-1 + epsVar * algebraMap ℂ Ambient (c.ν j)) := by
  change algebraMap ℂ Ambient 1 + epsVar * algebraMap ℂ Ambient (-c.ν j) = _
  rw [map_one, map_neg, mul_neg, neg_add_rev, neg_neg, add_comm]

end
end RF.CyclicRootRoles.At22.FixChart
