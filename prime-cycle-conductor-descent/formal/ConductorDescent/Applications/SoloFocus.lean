module

public import ConductorDescent.Applications.SoloTight
import ConductorDescent.Applications.RefinementContract
import ConductorDescent.Applications.UnitConclusion
import ConductorDescent.Applications.MotionReadFrame
import ConductorDescent.Applications.MotionRigidIff
import ConductorDescent.Applications.OddAcceptance

/-!
# A single family of bounded frames

Both height rows split a parity class modulo four and one
uses all four codes. The anchors are fifth roots. Only the
327 representatives of the two odd masks are needed.
-/

public section

namespace ConductorDescent.Solo

open Motion Refinement DigitCheck

open OddCatalog

/-- A remaining obstruction at an address of the roster. -/
@[expose]
def Focus (n : ℕ) : Prop :=
  ∃ A B U V, Frame A B U V 5 ∧ Limited U V 12 ∧
    oddSites U = leftMask n ∧ oddSites V = rightMask n ∧
    (Full U ∨ Full V) ∧ ¬Unsplit 4 U ∧ ¬Unsplit 4 V

variable {A B : CyclicTime 29 → ℂ} {U V : Heights} {n : ℕ}

private theorem directly (hn : n < 327) (hf : Frame A B U V 5)
    (hl : Limited U V 12) (hx : oddSites U = leftMask n) (hy : oddSites V = rightMask n) :
    Focus n := by
  have ho : OddPair (oddSites U) (oddSites V) := by
    rw [hx, hy, (physical hn).1, (physical hn).2]
    exact genuine (address_mem hn)
  obtain ⟨X, Y, hg, hm, h₁, h₂, hs⟩ := concentrate (a := 1) hf hl ho
  exact ⟨A, B, X, Y, hg, hm, h₁.trans hx, h₂.trans hy, hs,
    both_integer hn (h₁.trans hx) (h₂.trans hy) (hg.counts 0) hs⟩

private theorem move (hn : n < 327) (hf : Frame A B U V 5) (hl : Limited U V 12)
    (hr : Relates (oddSites U) (oddSites V) (leftMask n) (rightMask n)) : Focus n := by
  obtain ⟨a, b, c, e, ha, hc, hs, ht⟩ := hr
  rcases hc with rfl | rfl
  · exact directly hn (hf.read ha b e) ⟨fun _ => hl.1 _, fun _ => hl.2 _⟩
      (axis_mask ha hs) (axis_mask ha ht)
  have he := reverse_mask ht
  rw [recode_odd (g := id) (fun _ => rfl)] at he
  refine directly hn (hf.reflected.read ha b e) ⟨fun _ => hl.1 _, fun i => ?_⟩
    (axis_mask ha hs) (axis_mask ha he)
  rw [Function.comp_apply, reverse, abs_neg]
  exact hl.2 _

theorem failure_iff_focus : ¬StableFrom 2 ↔ ∃ n < 327, Focus n := by
  constructor
  · intro h
    obtain ⟨A, B, U, V, hf, hl, _, _, ho⟩ := failure_iff_fifth_selection.mp h
    obtain ⟨r, hr, hh⟩ := covers ho
    obtain ⟨n, hn, rfl⟩ := reaches hr
    rw [← (physical hn).1, ← (physical hn).2] at hh
    refine ⟨n, hn, ?_⟩
    rcases hh with he | he
    · exact move hn hf hl he
    exact move hn hf.swap hl.symm he
  rintro ⟨n, _, A, B, U, V, hf, _, _, _, _, hs, _⟩ h
  have hz := (fixed_iff_rigid.mp h 1 A B U V (hf.family (by decide))).1
  exact hs fun i j _ => by rw [hz, hz]

end ConductorDescent.Solo
