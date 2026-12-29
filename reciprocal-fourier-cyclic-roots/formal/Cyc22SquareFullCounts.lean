module

public import Cyc22SquareFullWeight
public import Cyc22SquareCentral
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

/-- Low non-square cases and the initial six diagonals. -/
abbrev SimpleShape (m n : ℕ) : Prop := m ≤ n ∧ n < 11 ∧ (m < n ∨ m < 6)

/-- Admissible pairs of given sizes with positive loss. -/
@[expose] def positiveSites (q : C22ProjectiveRoot) (m n : ℕ) : Finset Masks :=
  (shape m n).filter fun p => Fits p ∧ 0 < loss q (sites p)

/-- The additive decompositions are the written classification targets.
These values are not asserted to count physical masks by definition. -/
@[expose] def chartCount (m n : ℕ) : ℕ :=
  match m,n with
  | 4,4 => 48400
  | 6,7 => 12100
  | 7,8 => 43560 + 3*12100
  | 7,9 => 9680
  | 8,9 => 169400 + 48400 + 12100
  | 7,10 => 968
  | 8,10 => 14520 + 2420
  | 9,10 => 295240 + 33880 + 36300 + 84700
  | _,_ => 0

/-- Unit bound on losses and the expected counts for the simple shapes. -/
structure SimpleCounts (q : C22ProjectiveRoot) : Prop where
  cap : ∀ m n, SimpleShape m n → ∀ p ∈ shape m n, Fits p → loss q (sites p) ≤ 1
  count : ∀ m n, SimpleShape m n → (positiveSites q m n).card = chartCount m n

private theorem check_charts :
    ∀ m n : Fin 11, SimpleShape m.val n.val →
      (chartCount m.val n.val : ℤ) = expectedRaw m.val n.val := by
  decide

theorem simple_total {q : C22ProjectiveRoot} (h : SimpleCounts q)
    {m n : ℕ} (hs : SimpleShape m n) :
    (∑ p ∈ shape m n, trimmed q p) = expectedRaw m n := by
  have hc : (chartCount m n : ℤ) = expectedRaw m n :=
    check_charts ⟨m,lt_of_le_of_lt hs.1 hs.2.1⟩ ⟨n,hs.2.1⟩ hs
  rw [← hc,← h.count m n hs,positiveSites,← Finset.sum_boole]
  refine Finset.sum_congr rfl fun p hp => ?_
  by_cases hf : Fits p
  · have hu := h.cap m n hs p hp hf
    have hl := loss_nonneg q (sites p)
    rw [trimmed,ite_eq_left hf]
    by_cases he : 0 < loss q (sites p)
    · rw [ite_eq_left (show Fits p ∧ 0 < loss q (sites p) from ⟨hf,he⟩)]
      omega
    · have hn : ¬ (Fits p ∧ 0 < loss q (sites p)) := fun x => he x.2
      rw [ite_eq_right hn]
      omega
  · have hn : ¬ (Fits p ∧ 0 < loss q (sites p)) := fun x => hf x.1
    rw [trimmed,ite_eq_right hf,ite_eq_right hn]

/-- Five finite-field weighted totals, with no q-dependent target list.
Each total ranges over the canonically specified original-label cells. -/
structure FiveBands : Prop where
  six : bandTotal 6 = 1456840
  seven : bandTotal 7 = 1587520
  eight : bandTotal 8 = 11301400
  nine : bandTotal 9 = 8712000
  ten : bandTotal 10 = 29040000

theorem five_expected (h : FiveBands) {s : ℕ} (h₀ : 6 ≤ s) (h₁ : s ≤ 10) :
    bandTotal s = expectedRaw s s := by
  have he : s=6 ∨ s=7 ∨ s=8 ∨ s=9 ∨ s=10 := by omega
  rcases he with rfl|rfl|rfl|rfl|rfl
  · exact h.six
  · exact h.seven
  · exact h.eight
  · exact h.nine
  · exact h.ten

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
