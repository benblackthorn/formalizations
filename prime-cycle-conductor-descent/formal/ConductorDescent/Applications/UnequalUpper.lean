module

public import ConductorDescent.Applications.UnequalSlices
import ConductorDescent.Applications.UnequalAccounting
import ConductorDescent.Applications.UnequalTotal
import ConductorDescent.Applications.TripleCoverage
import Mathlib.Data.Fintype.Powerset

/-!
# Bounding the difference inventory

The five-site anchors occupy one interval in the previously
checked catalogue. Count admissible differences over that
interval by adding the bounds on each block.
-/

public section

namespace ConductorDescent.Unequal

open Motion DigitCheck

open Triples

/-- Every admissible triple with canonical five-set anchor. -/
@[expose]
noncomputable def triples : Finset Twin.Triple := by
  classical
  exact (@Finset.univ Twin.Triple (Fintype.ofFinite _)).filter fun x =>
    Reduced x.1 ∧ x.1.card = 5 ∧ Difference x.1 x.2.1 x.2.2

private noncomputable def part (a w : ℕ) : Finset Twin.Triple := by
  classical
  exact triples.filter fun x => ∃ p < w, seed (a + p) = x.1

variable {x : Twin.Triple} {a w n : ℕ}

theorem mem_triples : x ∈ triples ↔ Reduced x.1 ∧ x.1.card = 5 ∧ Difference x.1 x.2.1 x.2.2 := by
  classical
  simp [triples]

private theorem mem_part : x ∈ part a w ↔
    x ∈ triples ∧ ∃ p < w, seed (a + p) = x.1 := by
  classical
  simp [part]

private theorem bound (h : Budget a w n) : (part a w).card ≤ n := by
  induction h with
  | @piece a w d n hc hn =>
    rw [count] at hc
    split at hc
    · rename_i hv
      have hsub : part a w ⊆ union a w d := by
        rintro ⟨A, P, Q⟩ he
        rw [mem_part, mem_triples] at he
        change (Reduced A ∧ A.card = 5 ∧ Difference A P Q) ∧ (∃ p < w, seed (a + p) = A) at he
        obtain ⟨⟨_, _, hi⟩, p, hp, rfl⟩ := he
        exact hi.mem hp hv
      rw [← hc]
      refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add (slice_card _ _ _ _) ?_))
      split
      · exact Finset.card_empty.le
      exact slice_card _ _ _ _
    omega
  | @append a w n r m h g ih ig =>
    have hsub : part a (w + r) ⊆ part a w ∪ part (a + w) r := by
      intro y hy
      rw [mem_part] at hy
      rw [Finset.mem_union, mem_part, mem_part]
      obtain ⟨ht, p, hp, he⟩ := hy
      by_cases hh : p < w
      · exact .inl ⟨ht, _, hh, he⟩
      refine .inr ⟨ht, p - w, by omega, ?_⟩
      rwa [Nat.add_assoc, Nat.add_sub_cancel' (by omega)]
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add ih ig))

private theorem interval : OddCatalog.walk 30 seedColumn (fun _ => 1) 29 5 =
    DigitCheck.mask 183 ^^^ DigitCheck.mask 33 := by decide +kernel

theorem upper : triples.card ≤ 124000 := by
  apply le_trans _ (bound total)
  apply Finset.card_le_card
  intro y hy
  obtain ⟨hn, hc, _⟩ := mem_triples.mp hy
  obtain ⟨i, hi, he⟩ := hn.cover
  have hh := (bit_size (C := seedColumn) (seed_width hi) (by decide : 5 < 30)).mpr
    (show (seed i).card = 5 by rw [he, hc])
  rw [interval, Nat.testBit_xor, DigitCheck.mask, DigitCheck.mask,
    Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one] at hh
  have h₁ : 33 ≤ i := by
    by_contra! h
    simp [h, show i < 183 by omega] at hh
  have h₂ : i < 183 := by
    by_contra! h
    simp [Nat.not_lt.mpr h, Nat.not_lt.mpr h₁] at hh
  exact mem_part.mpr ⟨hy, i - 33, by omega, by rwa [Nat.add_sub_cancel' h₁]⟩

end ConductorDescent.Unequal
