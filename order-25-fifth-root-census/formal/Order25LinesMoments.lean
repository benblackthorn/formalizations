module

public import Order25LinesStatement
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! Use three moment identities over F₅ to show that a permutation f fixing zero is linear if x
↦ f(x) − x is also a permutation. -/

public section

namespace LegendrePairs.Order25.Lines

attribute [local instance] primeFiveFact

theorem self_iff {I : Type} [Fintype I] (f : I → I) :
    Function.Injective f ↔ Function.Surjective f := by
  apply Finite.injective_iff_surjective

theorem five_sum {R : Type} [AddCommMonoid R] (f : F → R) :
    (∑ i : F, f i) = f 0 + (f 1 + (f 2 + (f 3 + f 4))) := by
  have h : (Finset.univ : Finset F) = {0,1,2,3,4} := by decide
  rw [h, Finset.sum_insert (show (0 : F) ∉ ({1,2,3,4} : Finset F) by decide),
    Finset.sum_insert (show (1 : F) ∉ ({2,3,4} : Finset F) by decide),
    Finset.sum_insert (show (2 : F) ∉ ({3,4} : Finset F) by decide),
    Finset.sum_insert (show (3 : F) ∉ ({4} : Finset F) by decide),Finset.sum_singleton]

theorem residues (x : F) : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 := by
  exact (by decide : ∀ t : F, t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4) x

theorem mean (f : F → F) (hf : Function.Bijective f) : (∑ x, f x) = 0 := by
  let e := Equiv.ofBijective f hf
  calc
    _ = ∑ x : F, x := Equiv.sum_comp e (fun x => x)
    _ = 0 := by rw [five_sum]; decide

theorem square_mean (f : F → F) (hf : Function.Bijective f) :
    (∑ x, f x ^ 2) = 0 := by
  let e := Equiv.ofBijective f hf
  calc
    _ = ∑ x : F, x ^ 2 := Equiv.sum_comp e (fun x => x ^ 2)
    _ = 0 := by rw [five_sum]; decide

theorem cross_mean (f : F → F) (hf : Function.Bijective f)
    (hg : Function.Bijective (fun x => f x - x)) :
    (∑ x, x * f x) = 0 := by
  have he : (2 : F) * ∑ x, x * f x = 0 := by
    calc
      _ = ∑ x, (f x ^ 2 + x ^ 2 - (f x - x) ^ 2) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by ring
      _ = 0 := by
        rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,square_mean f hf,
          square_mean (fun x : F => x) (Equiv.refl F).bijective,
          square_mean (fun x => f x - x) hg]; simp
  exact (mul_eq_zero.mp he).resolve_left (by decide : (2 : F) ≠ 0)

/-- Over F₅, the three moments leave the square (b−2a)². -/
theorem three_moments (a b c d : F)
    (h₁ : a+b+c+d=0) (h₂ : a+2*b+3*c+4*d=0)
    (h₃ : a^2+b^2+c^2+d^2=0) : b=2*a ∧ c=3*a ∧ d=4*a := by
  have h5 : (5 : F) = 0 := by decide
  have hc : c = -3*a-2*b := by
    calc
      _ = -3*a-2*b + (4*(a+b+c+d) - (a+2*b+3*c+4*d)) := by ring
      _ = _ := by rw [h₁,h₂]; ring
  have hd : d = 2*a+b := by
    calc
      _ = 2*a+b + ((a+2*b+3*c+4*d) - 3*(a+b+c+d)) := by ring
      _ = _ := by rw [h₁,h₂]; ring
  have hz : (b-2*a)*(b-2*a) = 0 := by
    calc
      _ = (a^2+b^2+c^2+d^2) - 5*(2*a^2+4*a*b+b^2) := by rw [hc,hd]; ring
      _ = _ := by rw [h₃,h5]; ring
  have hb := sub_eq_zero.mp ((mul_eq_zero.mp hz).elim id id)
  refine ⟨hb,?_,?_⟩
  · calc
      _ = 3*a-5*(2*a) := by rw [hc,hb]; ring
      _ = _ := by rw [h5]; ring
  · rw [hd,hb]; ring

theorem multiple (f : F → F) (h0 : f 0 = 0) (hf : Function.Bijective f)
    (hg : Function.Bijective (fun x => f x - x)) (x : F) :
    f x = f 1*x := by
  have h₁ := mean f hf
  have h₂ := cross_mean f hf hg
  have h₃ := square_mean f hf
  rw [five_sum,h0] at h₁ h₃
  rw [five_sum] at h₂
  obtain ⟨h₂',h₃',h₄'⟩ := three_moments (f 1) (f 2) (f 3) (f 4)
    (by simpa only [add_assoc,zero_add] using h₁)
    (by simpa only [add_assoc,zero_add,zero_mul,one_mul] using h₂)
    (by simpa only [add_assoc,zero_add,show (0 : F)^2 = 0 by decide] using h₃)
  rcases residues x with rfl|rfl|rfl|rfl|rfl <;>
    simp only [h0,h₂',h₃',h₄',mul_zero,mul_one] <;> ring

end LegendrePairs.Order25.Lines
