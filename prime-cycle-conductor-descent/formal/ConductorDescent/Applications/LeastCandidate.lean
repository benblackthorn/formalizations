module

public import ConductorDescent.Applications.LeastMass
public import ConductorDescent.Applications.LeastWide
public import ConductorDescent.Applications.LeastDirection
import ConductorDescent.Applications.SoloFocus
import ConductorDescent.Applications.UnitConclusion
import ConductorDescent.Applications.LeastBound

/-!
# Necessary conditions on the two height vectors

After both minimizations, the normalized odd masks still
give a roster address. At this address keep the bound, the
two parity splits and the full row modulo four. In addition
the height vectors are primitive and have one direction,
with the width and population bounds below.
-/

public section

namespace ConductorDescent.MinimalMotion

open Motion

open DigitCheck Refinement

/-- Constraints on a pair of integer height vectors alone. -/
structure Candidate (n : ℕ) (U V : Heights) : Prop where
  limited : Limited U V 12
  first : oddSites U = leftMask n
  second : oddSites V = rightMask n
  full : Full U ∨ Full V
  split : ¬Unsplit 4 U ∧ ¬Unsplit 4 V
  primitive : Primitive U V
  direction : OneDirection U V
  widths : Wide U V
  even : 10 ≤ twos U + twos V
  moving : 35 ≤ mass U V

theorem failure_iff_candidate :
    ¬StableFrom 2 ↔
      ∃ n < 327, ∃ U V, Candidate n U V ∧ ∃ A B, Frame A B U V 5 := by
  constructor
  · intro h
    obtain ⟨A, B, U, V, hf, hl, ha, _, _⟩ := failure_iff_fifth_selection.mp h
    have hr : Realized (mass U V) 12 := ⟨_, _, _, _, hf, hl, rfl⟩
    obtain ⟨C, D, X, Y, r, hg, hm⟩ := least (active_mass ha) hr
    obtain ⟨n, hn, E, F, P, Q, hj, hk, hp, hq⟩ := hm.locate hg
    have hb := hk.bounded hj
    have h₁ := hk.full hj
    have h₂ := hk.primitive hj
    have h₃ : Limited P Q 12 :=
      ⟨fun i => (hk.limited.1 i).trans (by omega), fun i => (hk.limited.2 i).trans (by omega)⟩
    refine ⟨n, hn, P, Q, ?_, E, F, hj⟩
    exact ⟨h₃, hp, hq, h₁, Solo.both_integer hn hp hq (hj.counts 0) h₁, h₂,
      hk.direction hj, h₂.wide hj, ten_even hj h₁, hk.lower_mass hj⟩
  rintro ⟨n, hn, U, V, c, A, B, hf⟩
  exact Solo.failure_iff_focus.mpr ⟨n, hn, A, B, U, V, hf, c.limited, c.first, c.second,
    c.full, c.split⟩

end ConductorDescent.MinimalMotion
