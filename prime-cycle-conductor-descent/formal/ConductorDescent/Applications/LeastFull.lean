module

public import ConductorDescent.Applications.LeastPrimitive
public import ConductorDescent.Applications.RefinementContract
import ConductorDescent.Applications.MotionPermute

/-!
# A least frame uses all four codes

If neither row covers the residues modulo four, the sparse
tests make both high bits constant within each parity class.
The parity-preserving contraction then decreases the height
bound without introducing moving sites.
-/

public section

namespace ConductorDescent.MinimalMotion

open Motion

open Refinement

variable {A B : CyclicTime 29 → ℂ} {U V : Heights} {r : ℕ}

private theorem shorten (hr : 2 < r) (hu : ∀ i, |U i| ≤ (r : ℤ)) (j : CyclicTime 29) :
    |(later 4 ∘ U) j| ≤ ((r - 1 : ℕ) : ℤ) := by
  have := abs_le.mp (hu j)
  rw [Function.comp_apply, later, abs_le]
  omega

theorem Least.full (h : Least U V r) (hf : Frame A B U V 5) : Full U ∨ Full V := by
  have hp := h.primitive hf
  by_cases hr : r ≤ 2
  · have hl : Limited U V 2 :=
      ⟨fun i => (h.limited.1 i).trans (by omega), fun i => (h.limited.2 i).trans (by omega)⟩
    rcases hp.active with hu | hv
    · exact full_of_small (a := 1) hf hl hu
    exact (full_of_small (a := 1) hf.swap hl.symm hv).symm
  by_contra hn
  have ho := (hf.counts 4).odd_pair hp.odd
  have hc := hf.counts 0
  obtain ⟨hu, hv⟩ := sparse_codes ho hc (not_or.mp hn).1 (not_or.mp hn).2
  have hg := change_heights hf (g := later 4) (by decide)
    (hu.compatible (by decide) hc.marks.1) (hv.compatible (by decide) hc.marks.2)
  have hm (X : Heights) (i) (hi : X i = 0) : (later 4 ∘ X) i = 0 := by
    rw [Function.comp_apply, hi]
    decide
  have hx : 0 < mass (later 4 ∘ U) (later 4 ∘ V) := by
    obtain ⟨i, hi⟩ := Finset.card_pos.mp ho.first.1
    have hh := Int.odd_iff.mp (odd_mem.mp hi)
    refine positive.mpr (.inl ⟨Multiplicative.ofAdd i, fun he => ?_⟩)
    rw [Function.comp_apply] at he
    rw [← later_parity 4, he] at hh
    contradiction
  have hb := h.lower (s := r - 1) hg hx (mass_le (hm U) (hm V))
    ⟨shorten (by omega) h.limited.1, shorten (by omega) h.limited.2⟩
  omega

end ConductorDescent.MinimalMotion
