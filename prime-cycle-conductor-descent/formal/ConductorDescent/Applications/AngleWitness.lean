module

public import ConductorDescent.Applications.AngleTests
public import Mathlib.Data.Finset.Basic

/-!
# Recovering a multiplier from a nonzero mask

Every set bit in the intersection represents one and the same
multiplier for all entries. To justify the second test, a difference
between two signed residues gives an intersection with the shifted
and duplicated set of occupied bits.
-/

public section

namespace ConductorDescent.AngleTests

/-- Both kinds of permitted lift use the same multiplier on all labels. -/
@[expose]
def Fits (T : Finset ℕ) : Prop :=
  ∃ k < 66, ∀ i ∈ T, allowed k (radius (scale k * i)) = true

/-- Each label occurs as a difference of signed nonidentity labels. -/
@[expose]
def Spans (T : Finset ℕ) : Prop :=
  ∀ i ∈ T, ∃ a < 125, radius a ∈ T ∧ radius (i + a) ∈ T

private theorem extract {i k n : ℕ} (h : (candidates i n).testBit k = true) :
    k < n ∧ allowed k (radius (scale k * i)) = true := by
  induction n with
  | zero => simp [candidates] at h
  | succ n ih =>
    rw [candidates, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨Nat.lt_succ_of_lt (ih h).1, (ih h).2⟩
    split at h
    · next hs =>
        rw [Nat.testBit_two_pow, decide_eq_true_eq] at h
        exact ⟨by omega, h ▸ hs⟩
    rw [Nat.zero_testBit] at h
    contradiction

private theorem some_bit {M : ℕ} (h : M ≠ 0) : ∃ k, M.testBit k = true := by
  by_contra! h'
  exact h (Nat.eq_of_testBit_eq fun k => by
    rw [Nat.zero_testBit]
    exact Bool.eq_false_iff.mpr (h' k))

theorem fit_four {a b c : ℕ} (h : four a b c ≠ 0) :
    Fits {1, a, b, c} := by
  obtain ⟨k, hk⟩ := some_bit h
  simp only [four, Nat.testBit_and, Bool.and_eq_true] at hk
  obtain ⟨⟨⟨h₁, ha⟩, hb⟩, hc⟩ := hk
  refine ⟨k, (extract h₁).1, fun i hi => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · exact (extract h₁).2
  · exact (extract ha).2
  · exact (extract hb).2
  exact (extract hc).2

private theorem hit {a b c d i : ℕ} (hi : i < 125)
    (hm : radius i ∈ ({1, a, b, c, d} : Finset ℕ)) :
    (signed 1 ||| signed a ||| signed b ||| signed c ||| signed d).testBit i = true := by
  simp only [Finset.mem_insert, Finset.mem_singleton, radius, Nat.mod_eq_of_lt hi] at hm
  simp only [signed, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq]
  omega

private theorem link {a b c d i : ℕ} (hi : i < 125)
    (h : Spans {1, a, b, c, d}) (hm : i ∈ ({1, a, b, c, d} : Finset ℕ)) :
    linked (signed 1 ||| signed a ||| signed b ||| signed c ||| signed d) i = true := by
  obtain ⟨j, hj, hx, hy⟩ := h i hm
  have he := hit (Nat.mod_lt (i + j) (by decide : 0 < 125))
    (by simpa only [radius, Nat.mod_mod] using hy :
      radius ((i + j) % 125) ∈ ({1, a, b, c, d} : Finset ℕ))
  rw [linked, bne_iff_ne]
  intro h₀
  have hb := congrArg (fun x : ℕ => x.testBit j) h₀
  rw [Nat.testBit_and, Nat.testBit_shiftRight, hit hj hx, Bool.true_and,
    Nat.testBit_or, Nat.testBit_shiftLeft, Nat.zero_testBit] at hb
  by_cases ht : i + j < 125
  · rw [Nat.mod_eq_of_lt ht] at he
    rw [he, Bool.true_or] at hb
    contradiction
  rw [show (i + j) % 125 = i + j - 125 by omega] at he
  rw [he, decide_eq_true (show i + j ≥ 125 by omega), Bool.true_and, Bool.or_true] at hb
  contradiction

theorem fit_five {a b c d : ℕ} (ha : a < 125) (hb : b < 125)
    (hc : c < 125) (hd : d < 125) (hs : Spans {1, a, b, c, d})
    (h : check a b c d = true) : Fits {1, a, b, c, d} := by
  have h₀ := link (by decide : 1 < 125) hs (by simp)
  have h₁ := link ha hs (by simp)
  have h₂ := link hb hs (by simp)
  have h₃ := link hc hs (by simp)
  have h₄ := link hd hs (by simp)
  simp only [check, h₀, h₁, h₂, h₃, h₄, Bool.and_self, Bool.not_true,
    Bool.or_false, bne_iff_ne] at h
  obtain ⟨k, hk⟩ := some_bit h
  simp only [four, Nat.testBit_and, Bool.and_eq_true] at hk
  obtain ⟨⟨⟨⟨h₁, ha⟩, hb⟩, hc⟩, hd⟩ := hk
  refine ⟨k, (extract h₁).1, fun i hi => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact (extract h₁).2
  · exact (extract ha).2
  · exact (extract hb).2
  · exact (extract hc).2
  exact (extract hd).2

end ConductorDescent.AngleTests
