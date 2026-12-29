module

public import BHT11DirectSectors

import Mathlib.Algebra.BigOperators.Ring.Finset

public section

noncomputable section
namespace BHT11Direct.Sectors
open scoped Classical

/-- A symmetric character kernel; no decomposition or rank assumptions. -/
structure Pairing (G : Type) [AddCommGroup G] where
  /-- Complex character value pairing a frequency with a point of the additive group. -/
  pair : G → G → ℂ
  /-- Frequency and position can be interchanged. -/
  symmetric : ∀ a x, pair a x = pair x a
  /-- The zero frequency is the constant character one. -/
  zero : ∀ x, pair 0 x = 1
  /-- Addition of frequencies multiplies their character values. -/
  plus : ∀ a b x, pair (a+b) x = pair a x * pair b x
  /-- Only the zero frequency gives the trivial character. -/
  separates : ∀ a, (∀ x, pair a x = 1) → a = 0

namespace Pairing

variable {G : Type} [AddCommGroup G] (K : Pairing G)

theorem right_plus (a x y : G) : K.pair a (x+y) = K.pair a x * K.pair a y := by
  rw [K.symmetric a (x+y),K.plus,K.symmetric x a,K.symmetric y a]

/-- Translation by a fixed residue as a permutation of an additive frequency coordinate. -/
private def move (t : G) : Equiv.Perm G :=
  ⟨fun x => x+t,fun x => x-t,fun x => add_sub_cancel_right x t,fun x => sub_add_cancel x t⟩

variable [Fintype G]

theorem vanish (a : G) (h : a ≠ 0) : (∑ x, K.pair a x) = 0 := by
  by_contra ne
  apply h
  apply K.separates
  intro t
  apply mul_left_cancel₀ ne
  rw [mul_one,Finset.sum_mul]
  calc
    _ = ∑ x, K.pair a (move t x) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      exact (K.right_plus a x t).symm
    _ = _ := Equiv.sum_comp (move t) (K.pair a)

/-- Unnormalized Fourier coefficient with the positive character convention. -/
@[expose] def read (f : G → ℂ) (a : G) : ℂ := ∑ x, K.pair a x * f x

theorem translated (f : G → ℂ) (t a : G) :
    K.read (fun x => f (x-t)) a = K.pair a t * K.read f a := by
  unfold read
  rw [← Equiv.sum_comp (move t) (fun x => K.pair a x * f (x-t)),Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  change K.pair a (x+t) * f (x+t-t) = _
  rw [add_sub_cancel_right,K.right_plus]
  ring

theorem square (f : G → ℂ) (a : G) :
    K.read (K.read f) a = (Fintype.card G : ℂ) * f (-a) := by
  have inner (b : G) :
      (∑ x, K.pair a x * (K.pair x b * f b)) = (∑ x, K.pair (a+b) x) * f b := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [K.plus,K.symmetric b x,mul_assoc]
  unfold read
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [inner]
  rw [Finset.sum_eq_single (-a)]
  · simp only [add_neg_cancel,K.zero,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  · intro b _ h
    have ne : a+b ≠ 0 := by
      intro he
      apply h
      calc
        _ = -a + (a+b) := by rw [← add_assoc,neg_add_cancel,zero_add]
        _ = _ := by rw [he,add_zero]
    rw [K.vanish _ ne,zero_mul]
  · intro h
    exact (h (Finset.mem_univ _)).elim

private theorem size_ne (G : Type) [AddCommGroup G] [Fintype G] :
    (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero

theorem injective : Function.Injective K.read := by
  intro f g h
  funext a
  have e := congrArg (fun v : G → ℂ => K.read v (-a)) h
  change K.read (K.read f) (-a) = K.read (K.read g) (-a) at e
  rw [K.square,K.square,neg_neg] at e
  exact mul_left_cancel₀ (size_ne G) e

/-- Inverse Fourier sum using the negative character and the reciprocal group order. -/
def write (f : G → ℂ) (x : G) : ℂ := (Fintype.card G : ℂ)⁻¹ * K.read f (-x)

theorem write_read (f : G → ℂ) : K.write (K.read f) = f := by
  funext x
  rw [write,K.square,neg_neg,← mul_assoc,inv_mul_cancel₀ (size_ne G),one_mul]

theorem read_write (f : G → ℂ) : K.read (K.write f) = f := by
  have hi : Function.Injective K.write := by
    intro g h e
    apply K.injective
    funext a
    have eq := congrFun e (-a)
    simp only [write,neg_neg] at eq
    exact mul_left_cancel₀ (inv_ne_zero (size_ne G)) eq
  apply hi
  exact K.write_read (K.write f)

/-- Linear equivalence between functions on the group and their Fourier coefficients. -/
@[expose] def transform : (G → ℂ) ≃ₗ[ℂ] (G → ℂ) where
  toFun := K.read
  invFun := K.write
  left_inv := K.write_read
  right_inv := K.read_write
  map_add' f g := by
    funext a
    simp only [read,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c f := by
    funext a
    change K.read (c • f) a = c * K.read f a
    simp only [read,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring

end Pairing
end BHT11Direct.Sectors
