module

public import ConductorDescent.Applications.LeastEven
public import ConductorDescent.Applications.LeastLocate
import ConductorDescent.Applications.LeastWeights

/-!
# At least thirty-five moving sites in a least frame
-/

public section

namespace ConductorDescent.MinimalMotion

open Motion

open DigitCheck

variable {A B : CyclicTime 29 → ℂ} {U V : Heights} {r : ℕ}

private theorem combined (U : Heights) :
    (oddSites U).card + twos U ≤ (support U).card := by
  rw [oddSites, Finset.card_filter, support, Finset.card_filter,
    ← Multiplicative.ofAdd.sum_comp (fun i => if U i ≠ 0 then (1 : ℕ) else 0),
    twos, ← Multiplicative.ofAdd.sum_comp (fun i => if U i % 4 = 2 then (1 : ℕ) else 0),
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  split_ifs <;> omega

theorem Least.lower_mass (h : Least U V r) (hf : Frame A B U V 5) :
    35 ≤ mass U V := by
  obtain ⟨n, hn, C, D, X, Y, hg, hh, hx, hy⟩ := h.locate hf
  have h₁ := odd_bound hn
  rw [← hx, ← hy] at h₁
  have h₂ := ten_even hg (hh.full hg)
  have h₃ := combined X
  have h₄ := combined Y
  apply le_trans _ (hh.fewest _ _ h.moving ⟨A, B, U, V, hf, h.limited, rfl⟩)
  rw [mass]
  omega

end ConductorDescent.MinimalMotion
