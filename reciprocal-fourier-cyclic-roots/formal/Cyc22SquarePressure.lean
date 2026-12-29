module

public import Cyc22SquarePrimeCut
import Mathlib.Data.Finset.Card

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

theorem channel_union {X Y : Keys} {A B : Signal} (hx : Within X A) (hy : Within Y B) :
    Within (X ∪ Y) (A+B) ∧ Within (X ∪ Y) (A-B) := by
  have h (i : ZMod 11) (hi : i ∉ X ∪ Y) : A i = 0 ∧ B i = 0 := by
    constructor
    · by_contra hn
      exact hi (Finset.mem_union.mpr (Or.inl (hx i hn)))
    · by_contra hn
      exact hi (Finset.mem_union.mpr (Or.inr (hy i hn)))
  constructor
  · intro i hi
    by_contra hn
    exact hi (by rw [Pi.add_apply,(h i hn).1,(h i hn).2,zero_add])
  · intro i hi
    by_contra hn
    exact hi (by rw [Pi.sub_apply,(h i hn).1,(h i hn).2,sub_zero])

/-- If either channel vanishes identically, both channels are
supported in the double keys of the original input. -/
theorem channel_inter {X Y : Keys} {A B : Signal} (hx : Within X A) (hy : Within Y B)
    (hz : A+B = 0 ∨ A-B = 0) :
    Within (X ∩ Y) (A+B) ∧ Within (X ∩ Y) (A-B) := by
  have h (i : ZMod 11) (hi : i ∉ X ∩ Y) : A i = 0 ∧ B i = 0 := by
    have hs : A i = 0 ∨ B i = 0 := by
      by_cases ha : A i = 0
      · exact Or.inl ha
      · right
        by_contra hb
        exact hi (Finset.mem_inter.mpr ⟨hx i ha,hy i hb⟩)
    rcases hz with hp | hm
    · have he : A i + B i = 0 := congrFun hp i
      rcases hs with ha | hb
      · rw [ha,zero_add] at he
        exact ⟨ha,he⟩
      · rw [hb,add_zero] at he
        exact ⟨he,hb⟩
    · have he : A i - B i = 0 := congrFun hm i
      have hab := sub_eq_zero.mp he
      rw [hab] at hs ⊢
      exact ⟨hs.elim id id,hs.elim id id⟩
  constructor
  · intro i hi
    by_contra hn
    exact hi (by rw [Pi.add_apply,(h i hn).1,(h i hn).2,zero_add])
  · intro i hi
    by_contra hn
    exact hi (by rw [Pi.sub_apply,(h i hn).1,(h i hn).2,sub_zero])

/-- Two sharp pressure tests. On an unforced singular mask every
one of the four words is live and both comparisons must be strict. -/
theorem channel_pressure {q : C22ProjectiveRoot} {X Y C D : Keys} {A B : Signal}
    (hx : Within X A) (hy : Within Y B)
    (hp : Zeros C (ft q (A+B))) (hm : Zeros D (ft q (A-B)))
    (h₀ : max X.card Y.card ≤ (C ∪ D).card)
    (h₁ : (X ∩ Y).card ≤ min C.card D.card)
    (hedge : min X.card Y.card ≤ (C ∩ D).card ∨
      (X ∪ Y).card ≤ max C.card D.card) :
    A = 0 ∧ B = 0 := by
  rcases hedge with h | h
  · apply zero_if_one_slice hx hy hp hm h₀
    obtain ⟨ha,hb⟩ := zeros_inter hp hm
    rcases min_le_iff.mp h with hA | hB
    · exact Or.inl (prime_cut hx ha hA)
    · exact Or.inr (prime_cut hy hb hB)
  · obtain ⟨hA,hB⟩ := channel_union hx hy
    have hz : A+B = 0 ∨ A-B = 0 := by
      rcases le_max_iff.mp h with hC | hD
      · exact Or.inl (prime_cut hA hp hC)
      · exact Or.inr (prime_cut hB hm hD)
    obtain ⟨hP,hM⟩ := channel_inter hx hy hz
    exact both_zero (prime_cut hP hp (h₁.trans (min_le_left _ _)))
      (prime_cut hM hm (h₁.trans (min_le_right _ _)))

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
