module

public import PolynomialSums
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness

/-! Splitting at the dimension threshold forced by the side sizes. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

private theorem sumSpan_of_card {n k : ℕ} {A B : Finset (V n)}
    (hA : 2 ^ k ≤ A.card) (hB : 2 ^ k ≤ B.card) : SumSpan k A B := by
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp ((Nat.two_pow_pos k).trans_le hA)
  obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp ((Nat.two_pow_pos k).trans_le hB)
  let U := sideDirections A x₀ ⊔ sideDirections B y₀
  let difference (x : A) : U :=
    ⟨x.val - x₀, Submodule.mem_sup_left (Submodule.subset_span ⟨x, rfl⟩)⟩
  have hinj : Function.Injective difference := by
    intro x y heq
    exact Subtype.ext (sub_left_inj.mp (congrArg Subtype.val heq))
  have hcard := Fintype.card_le_of_injective difference hinj
  rw [Fintype.card_coe, Module.card_eq_pow_finrank (K := F), ZMod.card] at hcard
  refine ⟨x₀, hx₀, y₀, hy₀, ?_⟩
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hA.trans hcard)

/-- At level k the side sizes already force affine dimension at least k. -/
private theorem span_split_iff {n k : ℕ} (u : V n → V n → F) : SpanSplit k k u ↔ Splits k u := by
  constructor
  · rintro ⟨A, B, L, v, w, hA, hB, _, hsplit⟩
    exact ⟨A, B, L, v, w, hA, hB, hsplit⟩
  · rintro ⟨A, B, L, v, w, hA, hB, hsplit⟩
    exact ⟨A, B, L, v, w, hA, hB, sumSpan_of_card hA hB, hsplit⟩

/-- Taking r = k gives a splitting probability of at most 2^(-c k^(d+1)), up to rounding. -/
theorem rectangle_of_span (ht : SpanTail) (d : ℕ) (hd : 2 ≤ d) : RectangleTail d := by
  obtain ⟨C, hC, htail⟩ := ht d hd
  refine ⟨C, hC, ?_⟩
  intro n k b hk hkn hn hb g
  rw [Nat.pow_succ'] at hb
  simpa only [span_split_iff] using htail n k k b hk le_rfl hkn hn hb g

private theorem spanParityBad_eq {n k m D : ℕ} (g : V n → V n → V m) :
    SpanParityBad (D := D) k k g = ParityBad k g := by
  funext f
  simp only [SpanParityBad, ParityBad, span_split_iff]

/-- At level k the parity bound allows m output bits and b bits of failure exponent
when their sum is at most a constant times k^(d+1). -/
theorem parity_of_span (ht : SpanParityTail) (d : ℕ) (hd : 2 ≤ d) : ParityTail d := by
  obtain ⟨C, hC, htail⟩ := ht d hd
  refine ⟨C, hC, ?_⟩
  intro n k m b hk hkn hn hb g
  rw [Nat.pow_succ'] at hb
  rw [← spanParityBad_eq]
  exact htail n k k m b hk le_rfl hkn hn hb g

/-- For an unmasked tuple at level k, only terms of degree at least three on the
k-flat contribute to the output ceiling. -/
theorem ceiling_of_span (ht : SpanParityCeiling) (d : ℕ) (hd : 2 ≤ d) : ParityCeiling d := by
  intro n k m hkn f hf
  rw [← spanParityBad_eq] at hf
  simpa only [Nat.sub_self, zero_mul, add_zero] using ht d hd n k k m le_rfl hkn f hf

end PolynomialSums
