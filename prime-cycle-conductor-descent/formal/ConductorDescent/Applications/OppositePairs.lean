module

public import ConductorDescent.Applications.BinaryOverlap
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Ring.Unbundled.Basic

/-!
# Two points on a nonsquare line

The two horizontal coordinates and the two vertical coordinates
give ordered pairs of opposite difference types. They recover the
line uniquely. The arithmetic-geometric mean inequality now bounds
the total number of ordered pairs of distinct points on these lines.
-/

public section

namespace ConductorDescent.BinaryOverlap

private def positive (p : (ZMod 29 × ZMod 29)) : Prop := (p.1 - p.2) ^ 14 = 1

private instance (p : (ZMod 29 × ZMod 29)) : Decidable (positive p) := by
  unfold positive
  infer_instance

private def opposite (S : Finset (ZMod 29)) : Finset ((ZMod 29 × ZMod 29) × (ZMod 29 × ZMod 29)) :=
  let P := S.offDiag.filter positive
  let N := S.offDiag.filter fun p => ¬ positive p
  (P ×ˢ N) ∪ (N ×ˢ P)

variable {S : Finset (ZMod 29)} {q a b : (ZMod 29 × ZMod 29)}

private theorem line_equation (ha : a ∈ line S q) (hb : b ∈ line S q) :
    a.1 - b.1 = q.1 * (a.2 - b.2) := by
  rw [mul_sub]
  exact sub_eq_sub_iff_sub_eq_sub.mp
    ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)

private theorem second_distinct (ha : a ∈ line S q) (hb : b ∈ line S q) (hn : a ≠ b) :
    a.2 ≠ b.2 := by
  intro h
  have he := line_equation ha hb
  rw [h, sub_self, mul_zero, sub_eq_zero] at he
  exact hn (Prod.ext he h)

private theorem opposite_types (hq : q ∈ parameters)
    (ha : a ∈ line S q) (hb : b ∈ line S q) (hn : a ≠ b) :
    ((a.1, b.1), (a.2, b.2)) ∈ opposite S := by
  have hr := (Finset.mem_product.mp hq).1
  have hs := (Finset.mem_filter.mp hr).2
  have ht := (Finset.mem_product.mp (Finset.mem_filter.mp ha).1)
  have hu := (Finset.mem_product.mp (Finset.mem_filter.mp hb).1)
  have he := line_equation ha hb
  have hn₂ := second_distinct ha hb hn
  have hn₁ : a.1 ≠ b.1 := by
    have : Fact (Nat.Prime 29) := ⟨by decide⟩
    rw [← sub_ne_zero, he]
    exact mul_ne_zero (slope_nonzero hr) (sub_ne_zero.mpr hn₂)
  have hx : (a.1, b.1) ∈ S.offDiag := Finset.mem_offDiag.mpr ⟨ht.1, hu.1, hn₁⟩
  have hy : (a.2, b.2) ∈ S.offDiag := Finset.mem_offDiag.mpr ⟨ht.2, hu.2, hn₂⟩
  have hd : (-1 : ZMod 29) ≠ 1 := by decide
  simp only [opposite, Finset.mem_union, Finset.mem_product, Finset.mem_filter, hx, hy,
    true_and]
  simp only [positive, he, mul_pow, hs, neg_one_mul]
  rcases sign_cases _ (sub_ne_zero.mpr hn₂) with h | h
  · exact Or.inr ⟨by rw [h]; exact hd, h⟩
  exact Or.inl ⟨by rw [h, neg_neg], by rw [h]; exact hd⟩

private theorem unique_parameter {r : (ZMod 29 × ZMod 29)}
    (ha : a ∈ line S q) (hb : b ∈ line S q) (hn : a ≠ b)
    (hc : a ∈ line S r) (hd : b ∈ line S r) : q = r := by
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  have he := mul_right_cancel₀ (sub_ne_zero.mpr (second_distinct ha hb hn))
    ((line_equation ha hb).symm.trans (line_equation hc hd))
  refine Prod.ext he ?_
  rw [← (Finset.mem_filter.mp ha).2, ← (Finset.mem_filter.mp hc).2, he]

private theorem double_count (S : Finset (ZMod 29)) :
    ∑ q ∈ parameters, (line S q).offDiag.card ≤ (opposite S).card := by
  rw [← Finset.card_sigma]
  apply Finset.card_le_card_of_injOn
    (fun p => ((p.2.1.1, p.2.2.1), (p.2.1.2, p.2.2.2)))
  · intro p hp
    obtain ⟨hq, hl⟩ := Finset.mem_sigma.mp hp
    obtain ⟨ha, hb, hn⟩ := Finset.mem_offDiag.mp hl
    exact opposite_types hq ha hb hn
  rintro ⟨q, a, b⟩ hp ⟨r, c, d⟩ hr he
  obtain ⟨hx, hy⟩ := Prod.mk.inj he
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj hx
  obtain ⟨h₃, h₄⟩ := Prod.mk.inj hy
  obtain rfl := Prod.ext h₁ h₃
  obtain rfl := Prod.ext h₂ h₄
  obtain ⟨ha, hb, hn⟩ := Finset.mem_offDiag.mp (Finset.mem_sigma.mp hp).2
  obtain ⟨hc, hd, _⟩ := Finset.mem_offDiag.mp (Finset.mem_sigma.mp hr).2
  obtain rfl := unique_parameter ha hb hn hc hd
  rfl

theorem overlap_upper (S : Finset (ZMod 29)) :
    2 * (∑ q ∈ parameters, (line S q).offDiag.card) ≤
      (S.card * S.card - S.card) ^ 2 := by
  let P := S.offDiag.filter positive
  let N := S.offDiag.filter fun p => ¬ positive p
  have hu := (double_count S).trans (Finset.card_union_le (P ×ˢ N) (N ×ˢ P))
  rw [Finset.card_product, Finset.card_product, Nat.mul_comm N.card] at hu
  have he : P.card + N.card = S.offDiag.card :=
    Finset.card_filter_add_card_filter_not positive
  have ht := four_mul_le_sq_add P.card N.card
  rw [he, Finset.offDiag_card, Nat.mul_assoc] at ht
  omega

end ConductorDescent.BinaryOverlap
