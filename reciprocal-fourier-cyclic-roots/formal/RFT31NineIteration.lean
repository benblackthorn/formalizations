module

public import RFT31NineOrbitDefinitions
import Mathlib.Algebra.BigOperators.Fin

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster

/-- Sum of a natural-valued function over the initial segment of length n. -/
noncomputable abbrev addUntil (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun j acc => acc + f j) n

/-- Boolean conjunction over the initial segment of length n. -/
noncomputable abbrev allUntil (f : ℕ → Bool) (n : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun j acc => acc && f j) n

theorem addUntil_eq (f : ℕ → ℕ) (n : ℕ) :
    addUntil f n = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => exact (Finset.sum_range_zero f).symm
  | succ n ih =>
    change addUntil f n + f n = _
    rw [ih, Finset.sum_range_succ]

theorem add_time (f : Time → ℕ) :
    addUntil (fun n => f n) 26 = ∑ j : Time, f j := by
  rw [addUntil_eq, Finset.sum_range]
  apply Fintype.sum_equiv (ZMod.finEquiv 26).toEquiv
  intro j
  exact congrArg f (ZMod.natCast_zmod_val ((ZMod.finEquiv 26) j))

theorem each_of_all (f : ℕ → Bool) (n : ℕ) (h : allUntil f n = true)
    (j : ℕ) (hj : j < n) : f j = true := by
  induction n with
  | zero => exact (Nat.not_lt_zero _ hj).elim
  | succ n ih =>
    change (allUntil f n && f n) = true at h
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with he | hl
    · exact he.symm ▸ h₂
    · exact ih h₁ hl

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster
