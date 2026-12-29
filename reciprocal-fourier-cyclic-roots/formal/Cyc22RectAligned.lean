module

public import Cyc22RectMix

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

variable {X Y M N : Finset Key} {u v : Key → ℂ} {q : ℂ}

theorem survey_zero (law : ThreeLaw q X Y M N u v) (j : Read M N) :
    Change.mix (rows X Y) (upper q M N) (coeffs u v) j = 0 := by
  obtain ⟨⟨b,i⟩,enough,room⟩ := j
  rw [Change.mix_eq_sum,rows_split]
  cases b
  · let k : Read M N := ⟨(false,i),enough,room⟩
    change (∑ x ∈ X, u x*probe q (weights k) i x) +
      (∑ y ∈ Y, v y*probe q (weights k) i y)=0
    have ok : Survey M i (weights k) := proper k
    rw [mixed_probe,mixed_probe,long_watch law ok,neg_div,neg_add_cancel]
  · let k : Read M N := ⟨(true,i),enough,room⟩
    change (∑ x ∈ X, u x*probe q (weights k) i x) +
      (∑ y ∈ Y, v y * -probe q (weights k) i y)=0
    have ok : Survey N i (weights k) := proper k
    simp only [mul_neg,Finset.sum_neg_distrib]
    rw [mixed_probe,mixed_probe,short_watch law ok,add_neg_cancel]

/-- Vanishing of both input functions on their respective subsets. -/
@[expose] def dead (X Y : Finset Key) (u v : Key → ℂ) : Prop :=
  (∀ x ∈ X, u x=0) ∧ ∀ y ∈ Y, v y=0

theorem aligned_under (hq : IsPrimitiveRoot q 22) (law : ThreeLaw q X Y M N u v)
    (ord : Y.card≤X.card) (long : X.card≤M.card) (short : Y.card≤N.card)
    (cut : X.card≤10) : dead X Y u v := by
  have gone := (Change.free_iff (rows X Y) (upper q M N)).mp
    (independent hq ord long short cut) (coeffs u v) (survey_zero law)
  constructor
  · intro x hx
    exact gone (false,x) (Finset.mem_union.mpr (.inl (Finset.mem_image.mpr ⟨x,hx,rfl⟩)))
  · intro y hy
    exact gone (true,y) (Finset.mem_union.mpr (.inr (Finset.mem_image.mpr ⟨y,hy,rfl⟩)))

end Cyc22.Rect
