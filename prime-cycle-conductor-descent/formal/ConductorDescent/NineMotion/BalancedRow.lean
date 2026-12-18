module

public import ConductorDescent.NineMotion.LevelWeights
public import ConductorDescent.Applications.LeastCandidate

/-!
# A balanced row at every minimum obstruction

The two stationary levels and the sites of height two modulo
four leave room for at most forty odd sites. In the list of
odd masks this forces one row to have fifteen odd sites.
-/

public section

namespace ConductorDescent.NineMotion

open Motion HeightFactors MinimalMotion DigitCheck Finset

variable {U V : Heights} {A B : CyclicTime 29 → ℂ} {n : ℕ}

private theorem budget (h : Partition 6 (completedRow A) (completed U))
    (hz : ∃ i, U i = 0) : (oddSites U).card + twos U ≤ 25 := by
  have h₀ := five_weight h 0
  rw [ite_eq_left rfl] at h₀
  have h₁ := weight_pos h (member.mpr hz)
  have hk : (oddSites U).card + twos U + (sites U 0).card ≤ 29 := by
    rw [oddSites, twos, sites, card_filter, card_filter,
      ← Multiplicative.ofAdd.sum_comp (fun i => if U i % 4 = 2 then (1 : ℕ) else 0),
      ← sum_add_distrib, ← sum_add_distrib]
    have ht : (∑ _i : ZMod 29, (1 : ℕ)) = 29 := by
      rw [sum_const, card_univ, ZMod.card, smul_eq_mul, mul_one]
    conv_rhs => rw [← ht]
    exact sum_le_sum fun i _ => by split_ifs <;> omega
  omega

private theorem roster : ∀ i : Fin 327,
    (leftMask i.val).card = 15 ∨ (rightMask i.val).card = 15 ∨
      40 < (leftMask i.val).card + (rightMask i.val).card := by decide +kernel

/-- Exactly half the completed pentagons are odd on one row. -/
@[expose]
def Balanced (U : Heights) : Prop :=
  (∑ d ∈ levels U with d % 2 = 1, weight U d) = 3

theorem balanced_row (hn : n < 327) (h : MinimalMotion.Candidate n U V)
    (hf : Frame A B U V 5) : Balanced U ∨ Balanced V := by
  have hc := (hf.counts 0).marks
  have hu := budget hf.rows.1 hc.1
  have hv := budget hf.rows.2 hc.2
  have he := h.even
  have hr : (oddSites U).card = 15 ∨ (oddSites V).card = 15 ∨
      40 < (oddSites U).card + (oddSites V).card := by
    rw [h.first, h.second]
    exact roster ⟨n, hn⟩
  have := odd_weights hf.rows.1
  have := odd_weights hf.rows.2
  unfold Balanced
  omega

end ConductorDescent.NineMotion
