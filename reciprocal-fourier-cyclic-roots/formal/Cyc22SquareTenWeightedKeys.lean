module

public import Cyc22SquareTenPower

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

/-- Power weight multiplied by the quadratic vanishing at the two holes. -/
@[expose] def weightAt (d e : Z) (n : ℕ) (t : Z) := t^n*(t-d)*(t-e)

theorem weight_expand (d e : Z) (n : ℕ) (t : Z) :
    weightAt d e n t = t^(n+2) - (d+e)*t^(n+1) + d*e*t^n := by
  rw [weightAt,pow_add t n 2,pow_succ t n]
  ring

theorem signed_weight (σ : Signs) (d e : Z) (n : ℕ) :
    formSum σ (weightAt d e n) = stop σ d e n := by
  simp only [stop,digit,formSum,weight_expand,Finset.mul_sum,
    ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem total_weight (d e : Z) (n : ℕ) (hn : 1 ≤ n) (le : n ≤ 3) :
    (∑ t : Z, weightAt d e n t) = 0 := by
  simp only [weight_expand,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [vanish_powers (n+2) (by omega) (by omega),vanish_powers (n+1) (by omega) (by omega),
    vanish_powers n hn (by omega),mul_zero,mul_zero,sub_zero,add_zero]

/-- Sets meeting exactly at zero and missing two distinct positions. -/
structure Overlap (M N : Finset Z) (d e : Z) : Prop where
  holes : (M ∪ N)ᶜ = ({d,e} : Finset Z)
  common : M ∩ N = ({0} : Finset Z)
  apart : d ≠ e

variable {M N : Finset Z} {d e : Z}

theorem Overlap.read (o : Overlap M N d e) (t : Z) :
    t ∉ M ∧ t ∉ N ↔ t=d ∨ t=e := by
  have h : t ∈ (M ∪ N)ᶜ ↔ t=d ∨ t=e := by
    rw [o.holes,Finset.mem_insert,Finset.mem_singleton]
  simpa only [Finset.mem_compl,Finset.mem_union,not_or] using h

theorem Overlap.origin (o : Overlap M N d e) : 0 ∈ M ∧ 0 ∈ N :=
  Finset.mem_inter.mp (by rw [o.common]; simp)

theorem Overlap.cover (o : Overlap M N d e) : Covers M N d e := by
  intro t h k
  by_contra bad
  exact ((o.read t).mp (not_or.mp bad)).elim h k

theorem Overlap.zero (o : Overlap M N d e) (n : ℕ) (hn : 1 ≤ n) (le : n ≤ 3)
    (h : stop (signs M N) d e n = 0) :
    (∑ t ∈ M.erase 0, weightAt d e n t) = 0 := by
  have z : weightAt d e n 0=0 := by rw [weightAt,zero_pow (by omega : n ≠ 0),zero_mul,zero_mul]
  have u : formSum (signs M N) (weightAt d e n) =
      2 * (∑ t ∈ M, weightAt d e n t) := by
    refine half _ (total_weight d e n hn le) ?_ ?_
    · intro t ht kt
      rcases (o.read t).mp ⟨ht,kt⟩ with eq|eq <;>
        rw [eq,weightAt,sub_self] <;> ring
    · intro t m k
      have i : t ∈ M ∩ N := Finset.mem_inter.mpr ⟨m,k⟩
      rw [o.common,Finset.mem_singleton] at i
      exact i.symm ▸ z
  rw [Finset.sum_erase M z]
  rw [signed_weight,h] at u
  exact (mul_eq_zero.mp u.symm).resolve_left (by decide)

end Residue

end Decade

end Singleton

end Regular

end Grading

end Cyc22.Rect
