module

public import Cyc22SquareTenRead

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.CentralFold
  renaming CoeffRow → Signs

open Legendre.Kary.Signed.C22PrimeNewton renaming F → Z

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Regular

open Cyc22.LengthInterface

namespace Singleton

open Lag.Five

namespace Decade
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Sound
namespace Residue

variable {M N : Finset Z} {d e : Z}

/-- A signed sum over the full field, not an unsigned union of physical labels. -/
@[expose] def formSum (σ : Signs) (f : Z → Z) : Z := ∑ t : Z, (σ t : Z)*f t

theorem vanish_powers (n : ℕ) (hn : 1 ≤ n) (le : n ≤ 5) :
    (∑ t : Z, t^n) = 0 := by
  have eq : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases eq with rfl|rfl|rfl|rfl|rfl <;> decide

theorem half (f : Z → Z) (full : (∑ t : Z, f t)=0)
    (outside : ∀ t : Z, t ∉ M → t ∉ N → f t=0)
    (both : ∀ t : Z, t ∈ M → t ∈ N → f t=0) :
    formSum (signs M N) f = 2 * (∑ t ∈ M, f t) := by
  have eq : (∑ t ∈ M, f t) = ∑ t : Z, if t ∈ M then f t else 0 := by
    rw [← Finset.sum_filter]
    have r : Finset.univ.filter (fun t => t ∈ M) = M := by ext; simp
    rw [r]
  rw [eq,formSum,Finset.mul_sum]
  conv_lhs => rw [← add_zero (∑ t : Z, ((signs M N t):Z)*f t),← full,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro t _
  by_cases m : t ∈ M
  · by_cases n : t ∈ N
    · simp [both t m n]
    · simp [signs,m,n,two_mul]
  · by_cases n : t ∈ N
    · simp [signs,m,n]
    · simp [outside t m n]

/-- Power sum of the specified set of residues. -/
@[expose] def energy (M : Finset Z) (n : ℕ) : Z := ∑ t ∈ M, t^n

/-- Disjoint sets covering precisely the nonzero residues. -/
structure Apart (M N : Finset Z) : Prop where
  hole : (M ∪ N)ᶜ = ({0} : Finset Z)
  disjoint : M ∩ N = ∅

theorem Apart.read (p : Apart M N) (t : Z) : t ∉ M ∧ t ∉ N ↔ t=0 := by
  have e : t ∈ (M ∪ N)ᶜ ↔ t=0 := by rw [p.hole,Finset.mem_singleton]
  simpa only [Finset.mem_compl,Finset.mem_union,not_or] using e

theorem Apart.cover (p : Apart M N) : Covers M N 0 0 := by
  intro t h _
  by_contra bad
  exact h ((p.read t).mp (not_or.mp bad))

theorem Apart.moment (p : Apart M N) (n : ℕ) (hn : 1 ≤ n) (le : n ≤ 5) :
    digit (signs M N) n = 2*energy M n := by
  refine half (fun t => t^n) (vanish_powers n hn le) ?_ ?_
  · intro t m s
    rw [(p.read t).mp ⟨m,s⟩,zero_pow (by omega : n ≠ 0)]
  · intro t m s
    have i : t ∈ M ∩ N := Finset.mem_inter.mpr ⟨m,s⟩
    rw [p.disjoint] at i
    exact False.elim (Finset.notMem_empty _ i)

end Residue

end Decade

end Singleton

end Regular

end Grading

end Cyc22.Rect
