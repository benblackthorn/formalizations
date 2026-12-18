module

public import ConductorDescent.Applications.NineteenReduction
import ConductorDescent.Interval.NineteenWords
import ConductorDescent.Interval.NineteenPure
import ConductorDescent.Interval.NineteenUniform
import ConductorDescent.Boundary.Roots

/-!
# Reduction at nineteen to the two finite comparisons

The mixed case projects onto the fifth roots. When all shifts
use pentagons, project onto the fifth-primary part instead.
Thus one and the same pair of finite tests covers every odd
alphabet order prime to three.
-/

public section

namespace ConductorDescent.Interval.Nineteen

open Finset
open scoped Classical

universe u

variable {G : Type u} [Fintype G] [Group G] {k : ℕ}

/-- A pair at order nineteen yields one over a positive power of five. -/
theorem power_pair (ko : Odd k) (least : 5 = k.minFac) (n : Fintype.card G = 19)
    (some : (legendrePairs k G).Nonempty) :
    ∃ a : ℕ, (legendrePairs (5 ^ (a+1)) G).Nonempty := by
  obtain ⟨A,B,⟨J⟩⟩ := layout ko least n some
  by_cases mixed : MixedLag k A B
  · obtain ⟨e,f,h⟩ := J.histograms mixed
    have pair := (normalized_iff_flat_counts Nat.prime_five (Boundary.root_primitive 5
      (by decide)) (h := 4) (by rw [n]) e f).mpr h.flat_counts
    exact ⟨0,_,pair.1⟩
  exact J.pure mixed

end ConductorDescent.Interval.Nineteen
