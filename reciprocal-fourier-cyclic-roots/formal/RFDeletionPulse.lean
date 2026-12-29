module

public import RFLossPencil
import Mathlib.Data.Finset.Card

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Deletion

open Filter Topology Loss

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The new label d gets weight ε. Exactly one old label j finances
the move. At ε=1 the full vector is the standard separating direction. -/
noncomputable abbrev pulse (d j i : I) : ℂ :=
  (if i = d then 1 else 0) - if i = j then 1 else 0

/-- Deletion direction after subtracting the selected pulse. -/
noncomputable abbrev base (d j i : I) := direction j i - pulse d j i

omit [Fintype I] in
theorem pulse_sum (d j : I) (R : Finset I) :
    ∑ i ∈ R, pulse d j i =
      (if d ∈ R then (1 : ℂ) else 0) - if j ∈ R then 1 else 0 := by
  simp [pulse, Finset.sum_sub_distrib]

theorem pulse_total (d j : I) : ∑ i, pulse d j i = 0 := by
  rw [pulse_sum, ite_eq_left (Finset.mem_univ _), ite_eq_left (Finset.mem_univ _), sub_self]

theorem base_total (d j : I) : ∑ i, base d j i = 0 := by
  simp [base, direction, pulse, Finset.sum_sub_distrib]

theorem base_new {d j : I} (hj : j ≠ d) : base d j d = 0 := by
  simp [base, direction, pulse, Ne.symm hj]

theorem at_one (d j : I) : pencil (base d j) (pulse d j) 1 = direction j := by
  funext i
  rw [pencil, base, one_mul, sub_add_cancel]

theorem base_sum (d j : I) (R : Finset I) (hd : d ∉ R) :
    ∑ i ∈ R, base d j i =
      (R.card : ℂ) - if j ∈ R then ((Finset.univ.erase d).card : ℂ) else 0 := by
  have he : ((Finset.univ.erase d).card : ℂ) + 1 = (Fintype.card I : ℂ) := by
    rw [← Nat.cast_succ]
    exact congrArg (Nat.cast : ℕ → ℂ)
      ((Finset.card_erase_add_one (Finset.mem_univ d)).trans Finset.card_univ)
  by_cases h : j ∈ R <;>
    simp [base,direction,pulse,Finset.sum_sub_distrib,h,hd,← he]; ring

theorem breaks_old (d j : I) (R : Finset I) (hn : R.Nonempty) (hd : d ∉ R)
    (hs : R ≠ Finset.univ.erase d) : ∑ i ∈ R, base d j i ≠ 0 := by
  have hsub : R ⊆ Finset.univ.erase d := fun i hi =>
    Finset.mem_erase.mpr ⟨fun h => hd (h ▸ hi), Finset.mem_univ i⟩
  rw [base_sum d j R hd]
  by_cases h : j ∈ R
  · rw [ite_eq_left h, ne_eq, sub_eq_zero]
    exact fun he => hs (Finset.eq_of_subset_of_card_le hsub (Nat.cast_injective he).symm.le)
  · rw [ite_eq_right h, sub_zero]
    exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hn).ne'

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Deletion
