module

public import ConductorDescent.Applications.AngleWitness
public import Mathlib.Data.Finset.Card
import ConductorDescent.Applications.AngleRangeOne
import ConductorDescent.Applications.AngleRangeTwo
import ConductorDescent.Applications.AngleRangeThree
import ConductorDescent.Applications.AngleRangeFour
import ConductorDescent.Applications.DifferenceBits
import Mathlib.Order.Interval.Finset.Nat

/-!
# Lifts on sets of four or five signed labels

Read the arithmetic tests on sorted lists. With fewer than four
labels one can enlarge the set, since this first test does not use
any relations between occupied labels.
-/

public section

namespace ConductorDescent.AngleTests

open DifferenceTests

private theorem checked_five {d : ℕ} (hd : d < 63) : lists d = true := by
  have step {lo hi : ℕ} (h : segment lo hi = true) (hl : lo ≤ d) (hu : d < hi) :
      lists d = true := by
    have hs := below_at h hu
    exact (Bool.or_eq_true _ _ ▸ hs : decide (d < lo) = true ∨ lists d = true).resolve_left
      (fun e => hl.not_gt (of_decide_eq_true e))
  by_cases h₁ : d < 42
  · exact step checked_0_42 (by omega) h₁
  by_cases h₂ : d < 52
  · exact step checked_42_52 (by omega) h₂
  by_cases h₃ : d < 59
  · exact step checked_52_59 (by omega) h₃
  exact step checked_59_63 (by omega) hd

private theorem first {T : Finset ℕ} {n lo : ℕ} (hc : T.card = n + 1)
    (h : ∀ i ∈ T, lo < i ∧ i < 63) :
    ∃ a U, T = insert a U ∧ lo < a ∧ a < 63 ∧ U.card = n ∧
      ∀ i ∈ U, a < i ∧ i < 63 := by
  have hn : T.Nonempty := Finset.card_pos.mp (by omega)
  let a := T.min' hn
  have ha : a ∈ T := T.min'_mem hn
  refine ⟨a, T.erase a, (Finset.insert_erase ha).symm, (h a ha).1, (h a ha).2, ?_, ?_⟩
  · rw [Finset.card_erase_of_mem ha, hc, Nat.add_sub_cancel]
  intro i hi
  obtain ⟨he, hm⟩ := Finset.mem_erase.mp hi
  exact ⟨lt_of_le_of_ne (T.min'_le i hm) (Ne.symm he), (h _ hm).2⟩

private theorem remaining {T : Finset ℕ} (hT : ∀ i ∈ T, 0 < i ∧ i < 63)
    (i : ℕ) (hi : i ∈ T.erase 1) : 1 < i ∧ i < 63 := by
  obtain ⟨he, hm⟩ := Finset.mem_erase.mp hi
  have := hT i hm
  omega

theorem four_labels {T : Finset ℕ} (h₁ : 1 ∈ T) (hT : ∀ i ∈ T, 0 < i ∧ i < 63)
    (hc : T.card ≤ 4) : Fits T := by
  have ht : T.erase 1 ⊆ Finset.Icc 2 62 := by
    intro i hi
    have := remaining hT i hi
    exact Finset.mem_Icc.mpr (by omega)
  have hl : (T.erase 1).card ≤ 3 := by rw [Finset.card_erase_of_mem h₁]; omega
  obtain ⟨U, hu, hv, hc⟩ := Finset.exists_subsuperset_card_eq ht hl (by decide)
  have hb : ∀ i ∈ U, 1 < i ∧ i < 63 := fun i hi => by
    have := Finset.mem_Icc.mp (hv hi)
    omega
  obtain ⟨a, V, rfl, ha, _, hc, hb⟩ := first hc hb
  obtain ⟨b, W, rfl, hab, _, hc, hb⟩ := first hc hb
  obtain ⟨c, R, rfl, hbc, hc, hR, _⟩ := first hc hb
  rw [Finset.card_eq_zero.mp hR, Finset.insert_empty] at hu
  have he₁ := below_at checked_four hc
  have he₂ := below_at he₁ hbc
  have he := below_at he₂ hab
  rw [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at he
  obtain ⟨k, hk, hs⟩ := fit_four (he.resolve_left ha.not_ge)
  refine ⟨k, hk, fun i hi => hs _ ?_⟩
  by_cases h : i = 1
  · exact Finset.mem_insert.mpr (Or.inl h)
  exact Finset.mem_insert_of_mem (hu (Finset.mem_erase.mpr ⟨h, hi⟩))

theorem five_labels {T : Finset ℕ} (h₁ : 1 ∈ T) (hT : ∀ i ∈ T, 0 < i ∧ i < 63)
    (hc : T.card = 5) (hs : Spans T) : Fits T := by
  have hu : (T.erase 1).card = 4 := by rw [Finset.card_erase_of_mem h₁, hc]
  have hb := remaining hT
  obtain ⟨a, U, haU, ha, _, hU, hu⟩ := first hu hb
  obtain ⟨b, V, rfl, hab, _, hV, hv⟩ := first hU hu
  obtain ⟨c, W, rfl, hbc, _, hW, hw⟩ := first hV hv
  obtain ⟨d, R, rfl, hcd, hd, hR, _⟩ := first hW hw
  have ht : T = {1, a, b, c, d} := by
    rw [← Finset.insert_erase h₁, haU, Finset.card_eq_zero.mp hR, Finset.insert_empty]
  rw [ht] at hs ⊢
  have he₀ := checked_five hd
  unfold lists at he₀
  have he₁ := below_at he₀ hcd
  have he₂ := below_at he₁ hbc
  have he := below_at he₂ hab
  rw [Bool.or_eq_true, decide_eq_true_eq] at he
  exact fit_five (by omega) (by omega) (by omega) (by omega) hs (he.resolve_left ha.not_ge)

end ConductorDescent.AngleTests
