module

public import Cyc22SquareTenSums

public section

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

/-- All nonzero residues modulo eleven. -/
@[expose] def units11 : Finset Z := (Finset.univ : Finset Z).erase 0
/-- Positive quadratic character class of units modulo eleven. -/
@[expose] def pos11 : Finset Z := {1,3,4,5,9}
/-- Negative quadratic character class of units modulo eleven. -/
@[expose] def neg11 : Finset Z := {2,6,7,8,10}

/-- Boolean power-sum vanishing test for the four-position case. -/
@[expose] def passes4 (S : Finset Z) : Bool :=
  decide (energy S 1 = 0 ∧ energy S 2 = 0 ∧ energy S 3 = 0)

/-- Three product checks on power sums of degrees one to five. -/
@[expose] def passes5 (S : Finset Z) : Bool :=
  decide (energy S 1 * energy S 3 = energy S 2 * energy S 2 ∧
    energy S 1 * energy S 4 = energy S 2 * energy S 3 ∧
    energy S 1 * energy S 5 = energy S 3 * energy S 3)

variable {M N : Finset Z}

theorem from_three (x : Vanish3 (signs M N)) : Chain (signs M N) := by
  obtain ⟨a,b,c⟩ := x
  simp [Chain,a,b,c]

theorem Apart.small (p : Apart M N) (x : Vanish3 (signs M N)) :
    passes4 M = true := by
  have u (n : ℕ) (hn : 1 ≤ n) (le : n ≤ 3) (e : digit (signs M N) n=0) :
      energy M n=0 := by
    rw [p.moment n hn (by omega)] at e
    exact (mul_eq_zero.mp e).resolve_left (by decide)
  unfold passes4
  exact decide_eq_true ⟨u 1 (by decide) (by decide) x.1,
    u 2 (by decide) (by decide) x.2.1,u 3 (by decide) (by decide) x.2.2⟩

theorem Apart.large (p : Apart M N) (x : Chain (signs M N)) :
    passes5 M = true := by
  have t (a b c d : Z) (eq : 2*a*(2*b)=2*c*(2*d)) : a*b=c*d := by
    apply mul_left_cancel₀ (by decide : (4:Z) ≠ 0)
    exact (show 4*(a*b)=2*a*(2*b) by ring).trans
      (eq.trans (show 2*c*(2*d)=4*(c*d) by ring))
  unfold Chain at x
  rw [p.moment 1 (by decide) (by decide),p.moment 2 (by decide) (by decide),
      p.moment 3 (by decide) (by decide),p.moment 4 (by decide) (by decide),
      p.moment 5 (by decide) (by decide)] at x
  unfold passes5
  exact decide_eq_true ⟨t _ _ _ _ x.1,t _ _ _ _ x.2.1,t _ _ _ _ x.2.2⟩

theorem Apart.in_units (p : Apart M N) : M ⊆ units11 := by
  intro i hi
  exact Finset.mem_erase.mpr ⟨fun z => ((p.read i).mpr z).1 hi, Finset.mem_univ _⟩

theorem Apart.complement (p : Apart M N) : N = units11 \ M := by
  ext t
  simp only [Finset.mem_sdiff,units11,Finset.mem_erase,Finset.mem_univ,and_true]
  constructor
  · intro n
    refine ⟨fun z => ((p.read t).mpr z).2 n,fun m => ?_⟩
    have bad := Finset.mem_inter.mpr (show t ∈ M ∧ t ∈ N from ⟨m,n⟩)
    rw [p.disjoint] at bad
    exact Finset.notMem_empty _ bad
  · rintro ⟨ne,m⟩
    by_contra n
    exact ne ((p.read t).mp ⟨m,n⟩)

end Residue

end Decade

end Singleton

end Regular

end Grading

end Cyc22.Rect
