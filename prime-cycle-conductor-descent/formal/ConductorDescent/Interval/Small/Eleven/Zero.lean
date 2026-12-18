module

public import ConductorDescent.Interval.Small.Eleven.WaveExclusion
public import ConductorDescent.Interval.Small.Eleven.D9Checks
public import ConductorDescent.Interval.Small.Eleven.D15Checks
public import ConductorDescent.Interval.Small.Eleven.D21Checks

/-!
# Vanishing of the nontrivial coefficients at all large primes
-/

public section

namespace ConductorDescent.Interval.Small.ElevenSites

open Boundary SmallNorm Finset
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G} {z a b c : ℂ}
variable {n : ℕ} {W : G → ℂ}


theorem D9.verified : Tested 9 D9.c D9.r D9.pairs D9.trials := by
  refine ⟨D9.lines,D9.dots,D9.lookup,D9.tests,?_⟩
  decide +kernel

theorem D15.verified : Tested 15 D15.c D15.r D15.pairs D15.trials := by
  refine ⟨D15.lines,D15.dots,D15.lookup,D15.tests,?_⟩
  decide +kernel

theorem D21.verified : Tested 21 D21.c D21.r D21.pairs D21.trials := by
  refine ⟨D21.lines,D21.dots,D21.lookup,D21.tests,?_⟩
  decide +kernel

theorem Wave.vanishes (h : Wave k q A B W) (t : G) : W t = 0 := by
  by_contra ne
  have some : (live W).Nonempty := ⟨_,member.mpr ne⟩
  obtain ⟨D,allowed,alphabet⟩ := h.alphabet some
  rcases allowed with rfl | rfl | rfl
  · exact h.impossible some alphabet D9.verified (by decide)
  · exact h.impossible some alphabet D15.verified (by decide)
  exact h.impossible some alphabet D21.verified (by decide)

end ConductorDescent.Interval.Small.ElevenSites
