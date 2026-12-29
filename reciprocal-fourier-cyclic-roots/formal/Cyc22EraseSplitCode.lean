module

public import Cyc22EraseSplitShared
public import Cyc22EraseSplitUnshared

public section

/- The models below are integer-coded identities at one and
   the same complex q. A weight 11 vanishes only in the second
   component, never in the physical equation. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Trace
open scoped BigOperators Classical
open Dyad

/-- Integer coefficients encoding both a character value and a residue power moment. -/
@[expose] def Code (q : ℂ) (k : ℕ) (x : ℂ) (d : F) : Prop :=
  ∃ w : F → ℤ, (∑ t, (w t : ℂ) * chi q t) = x ∧ (∑ t, (w t : F) * t^k) = d

variable {q : ℂ} {k : ℕ} {x y : ℂ} {d e : F}

theorem code_finite {I : Type} [Fintype I] (w : I → ℤ) (a : I → F) :
    Code q k (∑ i, (w i : ℂ) * chi q (a i)) (∑ i, (w i : F) * (a i)^k) := by
  refine ⟨fold w a,?_,?_⟩
  all_goals
    unfold fold
    simp only [Int.cast_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single (a i)]
    · simp
    · intro t _ ne
      simp [Ne.symm ne]
    · simp

theorem Code.sub (a : Code q k x d) (b : Code q k y e) :
    Code q k (x-y) (d-e) := by
  obtain ⟨u,p,r⟩ := a
  obtain ⟨v,s,t⟩ := b
  refine ⟨fun i => u i - v i,?_,?_⟩
  · simp only [Int.cast_sub,sub_mul,Finset.sum_sub_distrib,p,s]
  · simp only [Int.cast_sub,sub_mul,Finset.sum_sub_distrib,r,t]

theorem Code.scale (a : Code q k x d) (n : ℤ) : Code q k ((n:ℂ)*x) ((n:F)*d) := by
  obtain ⟨u,p,r⟩ := a
  refine ⟨fun i => n * u i,?_,?_⟩
  · simp only [Int.cast_mul,mul_assoc,← Finset.mul_sum,p]
  · simp only [Int.cast_mul,mul_assoc,← Finset.mul_sum,r]

theorem Code.read (a : Code q k x d) (b : Code q k y e)
    (hq : IsPrimitiveRoot q 22) (pos : 0 < k) (small : k ≤ 5) (eqn : x = y) :
    d = e := by
  obtain ⟨w,first,second⟩ := a.sub b
  have z := first.trans (sub_eq_zero.mpr eqn)
  exact sub_eq_zero.mp (second.symm.trans (moment hq w id z k pos small))

/-- Character sum with negative signs on the indicated subset. -/
@[expose] def D (q : ℂ) (N : Finset F) (a : F) :=
  ∑ j : F, (sign N j : ℂ) * chi q (a*j)

theorem code_product (hq : IsPrimitiveRoot q 22) (N : Finset F) (a b : F) :
    Code q k (D q N a * D q N b) (productMoment N k a b) := by
  let w (p : F × F) := sign N p.1 * sign N p.2
  let h (p : F × F) := a*p.2 + b*p.1
  have c := code_finite (q := q) (k := k) w h
  have c₁ : (∑ p : F × F, (w p : ℂ) * chi q (h p)) = D q N a * D q N b := by
    unfold D
    rw [Fintype.sum_prod_type,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    simp only [w,h,Int.cast_mul,chi_add hq]
    ring
  have c₂ : (∑ p : F × F, (w p : F) * (h p)^k) = productMoment N k a b := by
    unfold productMoment price
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [w,h,Int.cast_mul,mul_assoc]
  rwa [c₁,c₂] at c

theorem disjoint_rows (hq : IsPrimitiveRoot q 22) {S Y N : Finset F}
    (s₃ : S.card = 3) (y₃ : Y.card = 3) (n₅ : N.card = 5)
    (cut : ∀ s ∈ S, ∀ t ∈ S, ∀ y ∈ Y, ∀ z ∈ Y,
      D q N (s-y) * D q N (t-z) = D q N (s-z) * D q N (t-y)) : False := by
  refine disjoint_contradiction s₃ y₃ n₅ ?_
  intro k lo hi s hs t ht y hy z hz
  exact (code_product hq N (s-y) (t-z)).read (code_product hq N (s-z) (t-y))
    hq (by linarith only [lo]) hi (cut s hs t ht y hy z hz)

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Trace
end
