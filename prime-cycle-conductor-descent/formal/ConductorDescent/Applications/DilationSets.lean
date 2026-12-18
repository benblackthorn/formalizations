module

public import ConductorDescent.Applications.DilationSums
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Prime.Defs
import ConductorDescent.Applications.DilationLists
import ConductorDescent.Applications.DifferenceBits
import Mathlib.Data.Finset.Max

/-!
# Padding a set of labels by repeated entries

An occupied generator contributes the representative one. List the
others in nondecreasing order, repeating the latest entry when the
set is exhausted.
-/

public section

namespace ConductorDescent.Dilation

open DifferenceTests

private theorem take_next {T : Finset ℕ} {n lo q : ℕ} (hc : T.card ≤ n + 1)
    (hl : 2 * lo ≤ q) (hb : ∀ i ∈ T, lo ≤ i ∧ 2 * i ≤ q) :
    ∃ a U, T ⊆ insert a U ∧ lo ≤ a ∧ 2 * a ≤ q ∧ U.card ≤ n ∧
      ∀ i ∈ U, a ≤ i ∧ 2 * i ≤ q := by
  by_cases h : T.Nonempty
  · let a := T.min' h
    have ha : a ∈ T := T.min'_mem h
    refine ⟨a, T.erase a, (Finset.insert_erase ha).symm.subset, (hb _ ha).1, (hb _ ha).2,
      by rw [Finset.card_erase_of_mem ha]; omega, ?_⟩
    intro i hi
    have hm := Finset.mem_of_mem_erase hi
    exact ⟨T.min'_le i hm, (hb i hm).2⟩
  rw [Finset.not_nonempty_iff_eq_empty.mp h]
  exact ⟨lo, ∅, by simp, le_rfl, hl, by simp, by simp⟩

private theorem take_two {T : Finset ℕ} {a q : ℕ} (hc : T.card ≤ 2)
    (hl : 2 * a ≤ q) (hb : ∀ i ∈ T, a ≤ i ∧ 2 * i ≤ q) :
    ∃ b c, T ⊆ {b, c} ∧ a ≤ b ∧ b ≤ c ∧ 2 * c ≤ q := by
  obtain ⟨b, U, hu, hab, hb, h₁, h₂⟩ := take_next hc hl hb
  obtain ⟨c, V, hv, hbc, hc, h₃, _⟩ := take_next h₁ hb h₂
  rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h₃), Finset.insert_empty] at hv
  exact ⟨b, c, hu.trans (Finset.insert_subset_insert _ hv), hab, hbc, hc⟩

theorem Lifts.subset {U T : Finset ℕ} {q : ℕ} (h : Lifts q U) (ht : T ⊆ U) : Lifts q T := by
  obtain ⟨d, hd, hl, hf⟩ := h
  have hm {x : ℤ} (hx : Admits q d T x) : Admits q d U x := by
    rcases hx with h | ⟨i, hi, he⟩
    · exact Or.inl h
    exact Or.inr ⟨i, ht hi, he⟩
  exact ⟨d, hd, hl, fun x y z w hx hy hz hw =>
    hf x y z w (hm hx) (hm hy) (hm hz) (hm hw)⟩

/-- Four occupied classes admit a lift for the remaining primes above 53. -/
theorem four_classes {q : ℕ} (hp : q.Prime) (hl : 53 < q) (hu : q ≤ 128)
    {T : Finset ℕ} (h₁ : 1 ∈ T) (hb : ∀ i ∈ T, 0 < i ∧ 2 * i ≤ q)
    (ht : T.card ≤ 4) : Lifts q T := by
  have hc : (T.erase 1).card ≤ 3 := by rw [Finset.card_erase_of_mem h₁]; omega
  obtain ⟨a, U, hU, ha, hl', ho, hr⟩ := take_next hc (by omega : 2 * 1 ≤ q)
    (fun i hi => hb i (Finset.mem_of_mem_erase hi))
  obtain ⟨b, c, hv, hab, hbc, hc⟩ := take_two ho hl' hr
  apply (four_sorted hp hl hu ha hab hbc hc).subset
  rw [← Finset.insert_erase h₁]
  exact Finset.insert_subset_insert _ (hU.trans (Finset.insert_subset_insert _ hv))

private theorem checked_three : below (fun c => below (fun b =>
    decide (b = 0) || first 25 1 b c != 0 || search 25 1 b c 12) (c + 1)) 13 = true := by
  decide +kernel

/-- At modulus 25 a support of size at most three always admits a lift. -/
theorem three_classes {T : Finset ℕ} (h₁ : 1 ∈ T) (hb : ∀ i ∈ T, 0 < i ∧ 2 * i ≤ 25)
    (ht : T.card ≤ 3) : Lifts 25 T := by
  have hc : (T.erase 1).card ≤ 2 := by rw [Finset.card_erase_of_mem h₁]; omega
  obtain ⟨b, c, hv, h₁b, hbc, hc⟩ := take_two hc (by decide : 2 * 1 ≤ 25)
    (fun i hi => hb i (Finset.mem_of_mem_erase hi))
  have he := below_at checked_three (by omega : c < 13)
  have hw := below_at he (by omega : b < c + 1)
  rw [Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at hw
  have hl : Lifts 25 {1, 1, b, c} := by
    rcases hw with (h | h) | h
    · omega
    · exact from_short (by decide) h
    exact from_search (by decide) (by decide) h
  simp only [Finset.insert_idem] at hl
  apply hl.subset
  rw [← Finset.insert_erase h₁]
  exact Finset.insert_subset_insert _ hv

end ConductorDescent.Dilation
