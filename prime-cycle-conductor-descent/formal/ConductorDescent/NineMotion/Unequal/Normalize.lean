module

public import ConductorDescent.NineMotion.TwoFour
import ConductorDescent.NineMotion.Unequal.Residual.Capacity
import ConductorDescent.Applications.ReflectedCounts
import Mathlib.Algebra.Field.ZMod

/-!
# A common system of coordinates for the unequal products

Reflect and exchange the factors as necessary to put the full
five-set second and the full ten-set first. Apply a common
dilation and translate the large product to normalize the ten-set. Translate the second factors
to center the selected holes. A final translation of the smaller
product leaves the differences unchanged and centers the five-set.
-/

public section

namespace ConductorDescent.NineMotion.Unequal

open OddCatalog Triples Finset

/-- Sizes after orienting both products. -/
structure Oriented (B A U V : Part) : Prop where
  bound : B.card ≤ 5
  five : A.card = 5
  ten : U.card = 10
  size : V.card = 9 ∨ V.card = 10
  combined : ∀ t, 5 ∣ differenceCount B A t + differenceCount U V t

variable {S T B A U V H : Part} {i : ℕ} {a : ZMod 29}

private theorem small_side (h : ProductSize S T 1 1) :
    ∃ B A : Part, B.card ≤ 5 ∧ A.card = 5 ∧
      ∀ t, differenceCount B A t = differenceCount S T t := by
  rcases h.complete with hs | ht
  · refine ⟨reflectedMask 0 T, reflectedMask 0 S, ?_, ?_, reflect_table 0 _ _⟩
    · rw [reflected_size]
      exact h.second.upper
    rw [reflected_size]
    exact hs
  exact ⟨S, T, h.first.upper, ht, fun _ => rfl⟩

private theorem large_side (h : ProductSize S T 2 2) :
    ∃ U V : Part, U.card = 10 ∧ (V.card = 9 ∨ V.card = 10) ∧
      ∀ t, differenceCount U V t = differenceCount S T t := by
  obtain ⟨⟨_, _, _⟩, ⟨_, _, _⟩, hs | ht, _⟩ := h
  · exact ⟨S, T, hs, by omega, fun _ => rfl⟩
  refine ⟨reflectedMask 0 T, reflectedMask 0 S, ?_, ?_, reflect_table 0 _ _⟩
  · rw [reflected_size]
    exact ht
  rw [reflected_size]
  omega

private theorem oriented (h : TwoFour) : ∃ B A U V, Oriented B A U V := by
  obtain ⟨S, T, C, D, h₁, h₂, h₃⟩ := h
  obtain ⟨B, A, hb, ha, he⟩ := small_side h₁
  obtain ⟨U, V, hu, hv, hf⟩ := large_side h₂
  refine ⟨B, A, U, V, hb, ha, hu, hv, fun t => ?_⟩
  rw [he, hf]
  exact h₃ t

private theorem Oriented.change (h : Oriented B A U V) (ha : a ≠ 0) (b c d : ZMod 29) :
    Oriented (pull a (b+c) B) (pull a c A) (pull a (b+d) U) (pull a d V) := by
  refine ⟨?_, ?_, ?_, ?_, fun t => ?_⟩
  · rw [pull_card ha]
    exact h.bound
  · rw [pull_card ha, h.five]
  · rw [pull_card ha, h.ten]
  · rw [pull_card ha]
    exact h.size
  rw [Capacity.change_count ha, Capacity.change_count ha]
  exact h.combined _

private theorem Oriented.budget (h : Oriented B A U V) : mass U V ≤ limit V :=
  charge_bound h.bound h.five h.ten (by have := h.size; omega) h.combined

private theorem Oriented.missing (h : Oriented B A U V) (hn : Twin.Normal U) :
    ∃ j < 4914, ∃ z, Valid (holesAt j, U, pull 1 z V) := by
  have hs := h.size
  have hm := h.budget
  unfold mass limit at hm
  have hd : 14 - V.card ≤ (differenceSet U V)ᶜ.card := by
    rw [card_compl, ZMod.card]
    split at hm <;> omega
  obtain ⟨H, he, hh⟩ := exists_subset_card_eq hd
  obtain ⟨j, hj, z, hz⟩ := cover_holes (show H.card = 4 ∨ H.card = 5 by omega)
  have h₀ : (1 : ZMod 29) ≠ 0 := by decide
  have hc := pull_card h₀ z (holesAt j)
  rw [hz] at hc
  refine ⟨j, hj, z, hole_size hj, hole_center hj, hn, ?_, ?_⟩
  · simp only [pull_card h₀]
    omega
  intro y hy
  rw [free, mem_compl, mem_differenceSet]
  rintro ⟨t, ht, x, hx, rfl⟩
  rw [pull_mem, one_mul] at hy
  have ht' : t-z ∈ H := by
    rw [← hz, pull_mem, one_mul, sub_add_cancel]
    exact ht
  apply mem_compl.mp (he ht')
  exact mem_differenceSet.mpr ⟨_, hy, _, hx, by rw [← sub_sub, sub_sub_cancel]⟩

private theorem Match.absurd (h : Match i B A) : False := by
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  obtain ⟨u, hu, w, z, hw, hz⟩ := Tiny.cover (show Tiny A from .inr (.inl h.small))
  let c := -z/w
  have he : Capacity.smallMask u w.val = pull 1 c A := by
    rw [Capacity.smallMask, ZMod.natCast_zmod_val, ← hz, pull_twice, mul_one,
      show w*c = -z from mul_div_cancel₀ _ hw, neg_add_cancel]
  have h₁ : (seed u).card = 5 := by rw [← pull_card hw z, hz, h.small]
  obtain ⟨hl, hh⟩ := five_range hu h₁
  have h₀ : (1 : ZMod 29) ≠ 0 := one_ne_zero
  have hm : Match i (pull 1 (0+c) B) (Capacity.smallMask u w.val) := by
    rw [he]
    refine ⟨h.index, ?_, ?_, h.large, fun t => ?_⟩
    · rw [pull_card h₀, h.small]
    · rw [pull_card h₀]
      exact h.bounded
    rw [Capacity.change_count h₀, one_mul, add_zero]
    exact h.combined _
  exact hm.excluded hl hh (Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero _).mp hw)) w.val_lt

private theorem Oriented.absurd (h : Oriented B A U V) (hn : Twin.Normal U) : False := by
  obtain ⟨j, _, z, hv⟩ := h.missing hn
  have h' := h.change (by decide : (1 : ZMod 29) ≠ 0) (-z) z z
  rw [neg_add_cancel, pull_id, pull_id] at h'
  obtain ⟨i, hi, he⟩ := survivors hv h'.budget
  have hm : Match i B (pull 1 z A) := by
    refine ⟨hi, h'.five, h'.bound, ?_, fun t => ?_⟩
    · rw [he]
      exact h'.size.elim (fun hh => hh.le.trans (by decide)) Eq.le
    rw [amount, he]
    exact h'.combined t
  exact hm.absurd

theorem impossible : ¬ TwoFour := by
  intro h
  obtain ⟨B, A, U, V, hp⟩ := oriented h
  obtain ⟨i, hi, a, b, ha, hb⟩ := Twin.normalize hp.ten
  have h' := hp.change ha 0 0 b
  rw [zero_add b, hb] at h'
  exact h'.absurd (Twin.normal_seed hi)

end ConductorDescent.NineMotion.Unequal
