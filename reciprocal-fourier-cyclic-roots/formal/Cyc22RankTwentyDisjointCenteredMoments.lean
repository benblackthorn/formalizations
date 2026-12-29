module

public import Cyc22RankTwentyDisjointSignMoments
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

public section

/-! There are eleven original keys and the negative mask has five elements. In particular no key
has been assumed missing before centering; the positive class has six keys. For degrees up to
four the unweighted F_11 power sum is zero, so the actual signed moment is -2 times the
negative-mask power sum. The fixed scalar identity -2·5=1 gives the degree-zero moment and the
geometric moments force the raw mask sums 5·θ^k. Translating every selected key by -θ, θ=m_1,
preserves cardinality and makes all four nonconstant power sums zero by the binomial theorem. No
Newton, Paley case, characteristic-zero rank or data is used. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- The exact residue sign on all eleven sites, not a word on ten
sites with a separately supplied value at zero. -/
@[expose] def c22Rank20DisjointMinusWord (T : Finset (ZMod 11)) (x : ZMod 11) : ZMod 11 :=
  if x ∈ T then -1 else 1

theorem c22Rank20_disjointMinusWord_moment_eq_negativeMaskSum
    (T : Finset (ZMod 11)) (k : ℕ) (hk : k ≤ 9) :
    c22Rank20DisjointSignMoment (c22Rank20DisjointMinusWord T) k =
      -(2 : ZMod 11) * (∑ x ∈ T, x^k) := by
  classical
  let f (x : ZMod 11) := if x ∈ T then -(2 : ZMod 11) * x^k else 0
  have hPoint (x : ZMod 11) : c22Rank20DisjointMinusWord T x*x^k = x^k + f x := by
    by_cases hx : x ∈ T
    · simp only [c22Rank20DisjointMinusWord,f,ite_eq_left hx]
      ring
    · simp only [c22Rank20DisjointMinusWord,f,ite_eq_right hx,one_mul,add_zero]
  have hF : (∑ x : ZMod 11, f x) = ∑ x ∈ T, -(2 : ZMod 11)*x^k := by
    symm
    calc
      _ = ∑ x ∈ T, f x := Finset.sum_congr rfl
        (fun x hx => (ite_eq_left hx).symm)
      _ = _ := Finset.sum_subset (Finset.subset_univ T) (fun x _ hx => ite_eq_right hx)
  calc
    _ = ∑ x : ZMod 11, (x^k + f x) := Finset.sum_congr rfl (fun x _ => hPoint x)
    _ = _ := by
      rw [Finset.sum_add_distrib,c22Rank20_zmod11_power_sum_eq_zero k hk,zero_add,hF,Finset.mul_sum]

private theorem c22Rank20_negativeTwo_mul_five : (-(2 : ZMod 11))*5 = 1 := by
  have h11 : (11 : ZMod 11) = 0 := ZMod.natCast_self 11
  calc
    _ = 1-(11 : ZMod 11) := by ring
    _ = 1 := by rw [h11,sub_zero]

/-- The literal center is the first signed moment, not an independent translation parameter. -/
theorem c22Rank20_disjointMinusWord_centered_powerSums
    (T : Finset (ZMod 11)) (hCard : T.card = 5) :
    let m := c22Rank20DisjointSignMoment (c22Rank20DisjointMinusWord T)
    let theta := m 1
    let U := T.image (fun x => x-theta)
    (m 2 = theta^2 ∧ m 3 = theta^3 ∧ m 4 = theta^4) →
      U.card = 5 ∧ (∀ k : ℕ, 0 < k → k ≤ 4 → (∑ x ∈ U, x^k) = 0) := by
  intro m theta U hGeom
  have hP0 : (∑ x ∈ T, x^(0 : ℕ)) = (5 : ZMod 11) := by
    simp only [pow_zero,Finset.sum_const,nsmul_eq_mul,mul_one,hCard,Nat.cast_ofNat]
  have hm0 : m 0 = 1 := by
    calc
      _ = -(2 : ZMod 11)*(∑ x ∈ T, x^(0 : ℕ)) :=
        c22Rank20_disjointMinusWord_moment_eq_negativeMaskSum T 0 (by decide)
      _ = _ := by rw [hP0,c22Rank20_negativeTwo_mul_five]
  have hMk (k : ℕ) (hk : k ≤ 4) : m k = theta^k := by
    have hCases : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 := by omega
    rcases hCases with rfl | rfl | rfl | rfl | rfl
    · simpa only [pow_zero] using hm0
    · exact (pow_one theta).symm
    · exact hGeom.1
    · exact hGeom.2.1
    · exact hGeom.2.2
  have hNonzero : -(2 : ZMod 11) ≠ 0 := fun h =>
    zero_ne_one (by simpa only [h,zero_mul] using c22Rank20_negativeTwo_mul_five)
  have hPower (k : ℕ) (hk : k ≤ 4) : (∑ x ∈ T, x^k) = (5 : ZMod 11)*theta^k := by
    apply mul_left_cancel₀ hNonzero
    calc
      _ = m k := (c22Rank20_disjointMinusWord_moment_eq_negativeMaskSum T k (by omega)).symm
      _ = theta^k := hMk k hk
      _ = _ := by rw [← mul_assoc,c22Rank20_negativeTwo_mul_five,one_mul]
  have hInjective : Function.Injective (fun x : ZMod 11 => x-theta) := by
    intro x y h
    calc
      x = x-theta+theta := (sub_add_cancel _ _).symm
      _ = y-theta+theta := congrArg (fun t : ZMod 11 => t+theta) h
      _ = y := sub_add_cancel _ _
  have hU : U.card = 5 := (Finset.card_image_of_injective _ hInjective).trans hCard
  refine ⟨hU,?_⟩
  intro k hkpos hk
  calc
    _ = ∑ x ∈ T, (x-theta)^k := Finset.sum_image hInjective.injOn
    _ = ∑ x ∈ T, ∑ j ∈ Finset.range (k+1), x^j * (-theta)^(k-j) * (k.choose j : ZMod 11) :=
      Finset.sum_congr rfl (fun x _ => by rw [sub_eq_add_neg,add_pow])
    _ = ∑ j ∈ Finset.range (k+1), ∑ x ∈ T, x^j * (-theta)^(k-j) * (k.choose j : ZMod 11) :=
      Finset.sum_comm
    _ = ∑ j ∈ Finset.range (k+1),
        (∑ x ∈ T, x^j) * (-theta)^(k-j) * (k.choose j : ZMod 11) := by simp only [Finset.sum_mul]
    _ = (5 : ZMod 11) * (theta + -theta)^k := by
      rw [add_pow,Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j hj
      have hJ : j < k+1 := Finset.mem_range.mp hj
      rw [hPower j (by omega)]
      ring
    _ = 0 := by rw [add_neg_cancel,zero_pow (ne_of_gt hkpos),mul_zero]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
