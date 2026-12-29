module

public import BHT11ShiftSeed
public import BHC5BalanceTensor

import BHC5LiteralClock

public section

/-! Both ordered Gram identities for one literal shift chart. -/
noncomputable section
open Butson.FourierLetter Butson.SheetMeasure
open scoped ComplexConjugate
namespace Butson.ShiftChart

variable {ℓ : ℕ} [Fact ℓ.Prime]

variable {ξ : ℂ}

private theorem pencil (hz : IsPrimitiveRoot ξ ℓ) (f g : ZMod ℓ → (ZMod ℓ)) (r c : ZMod ℓ)
    (e : ∀ x, f x + -(g x) = r * x + c) :
    (∑ x, tone ξ (f x) * conj (tone ξ (g x))) =
      (if r = 0 then ((ℓ : ℕ) : ℂ) else 0) * tone ξ c := by
  rw [← tone_sum hz r, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Partial.tone_neg hz, ← tone_add hz, ← tone_add hz, e]

private theorem permuted (hz : IsPrimitiveRoot ξ ℓ) (a b : ZMod ℓ) (p : Equiv.Perm (ZMod ℓ)) :
    (∑ k, ((ℓ : ℕ) : ℂ) * tone ξ ((a-b) * p k)) =
      if a = b then (Fintype.card (AxisAt ℓ) : ℂ) else 0 := by
  have h : (∑ k, tone ξ ((a-b) * p k)) = ∑ j : ZMod ℓ, tone ξ ((a-b) * j) :=
    Fintype.sum_equiv p _ _ (fun _ => rfl)
  rw [← Finset.mul_sum, h, tone_sum hz]
  by_cases e : a = b <;> simp [sub_eq_zero, e]

theorem rows (hz : IsPrimitiveRoot ξ ℓ) (π : ZMod ℓ → Equiv.Perm (ZMod ℓ))
    (D : ZMod ℓ → (ZMod ℓ) → (ZMod ℓ)) :
    Physical.Gram (fun i j => seed ξ π D i j) := by
  rintro ⟨s,a⟩ ⟨t,b⟩
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ k : ZMod ℓ, (if π k s - π k t = 0 then ((ℓ : ℕ) : ℂ) else 0) *
        tone ξ ((a-b)*k + (D s k - D t k)) := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      exact pencil hz (fun x => exponent π D (s,a) (k,x))
        (fun x => exponent π D (t,b) (k,x)) (π k s - π k t) ((a-b)*k + (D s k - D t k)) (by
          intro x
          simp only [exponent]
          ring)
    _ = _ := by
      by_cases e : s = t
      · subst t
        simpa [Prod.mk.injEq] using permuted hz a b (Equiv.refl (ZMod ℓ))
      · have ne : (s,a) ≠ (t,b) := fun h => e (congrArg Prod.fst h)
        rw [ite_eq_right ne]
        refine Finset.sum_eq_zero (fun k _ => ?_)
        have h : π k s - π k t ≠ 0 :=
          fun h => e ((π k).injective (sub_eq_zero.mp h))
        rw [ite_eq_right h, zero_mul]

theorem cols (hz : IsPrimitiveRoot ξ ℓ) (π : ZMod ℓ → Equiv.Perm (ZMod ℓ))
    (D : ZMod ℓ → (ZMod ℓ) → (ZMod ℓ)) :
    Physical.Gram (fun i j => seed ξ π D j i) := by
  rintro ⟨k,x⟩ ⟨l,y⟩
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ s : ZMod ℓ, (if k - l = 0 then ((ℓ : ℕ) : ℂ) else 0) *
        tone ξ ((x-y)*π k s + (π k s - π l s)*y + (D s k - D s l)) := by
      refine Finset.sum_congr rfl (fun s _ => ?_)
      exact pencil hz (fun a => exponent π D (s,a) (k,x))
        (fun a => exponent π D (s,a) (l,y)) (k-l)
        ((x-y)*π k s + (π k s - π l s)*y + (D s k - D s l)) (by
          intro a
          simp only [exponent]
          ring)
    _ = _ := by
      by_cases e : k = l
      · subst l
        simpa [Prod.mk.injEq] using permuted hz x y (π k)
      · have ne : (k,x) ≠ (l,y) := fun h => e (congrArg Prod.fst h)
        have h : k-l ≠ 0 := fun h => e (sub_eq_zero.mp h)
        rw [ite_eq_right ne]
        exact Finset.sum_eq_zero (fun _ _ => by rw [ite_eq_right h, zero_mul])

theorem balanced (hz : IsPrimitiveRoot ξ ℓ) (π : ZMod ℓ → Equiv.Perm (ZMod ℓ))
    (D : ZMod ℓ → (ZMod ℓ) → (ZMod ℓ)) :
    Physical.Balanced (seed ξ π D) := by
  refine ⟨?_, rows hz π D, cols hz π D⟩
  intro i j
  simp only [seed, Matrix.of_apply, Partial.tone_neg hz, ← tone_add hz, add_neg_cancel]
  simp [tone]

end Butson.ShiftChart
end
