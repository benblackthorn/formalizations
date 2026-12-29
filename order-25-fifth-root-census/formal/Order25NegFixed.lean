module

import Mathlib.LinearAlgebra.Dimension.Constructions

public import Order25NegLines
public import Order25TameRow
import Mathlib.Algebra.Field.ZMod

/-! Compute the dimension and fixed count for negation of the rows. -/

public section

noncomputable section
namespace Order25.RowIncidence.Geometry.Reversal
attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact
open Module TameRow
open scoped Classical

/-- Pull an anchored row function back by negating its argument. -/
@[expose]
def back : W →ₗ[F] W where
  toFun w := ⟨fun s => w.val (-s),by
    change w.val (-0) = 0
    rw [neg_zero]
    exact w.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Put the first value at ±1, the second at ±2 and zero at the origin. -/
def place (x : F × F) (s : F) : F :=
  if s=0 then 0 else if s=1 ∨ s= -1 then x.1 else x.2

/-- Embed a pair of field elements as the values of an even anchored function on opposite pairs. -/
def put : (F × F) →ₗ[F] W where
  toFun x := ⟨place x,by change place x 0 = 0; rw [place,ite_eq_left rfl]⟩
  map_add' x y := by
    apply Subtype.ext
    funext s
    change place (x+y) s = place x s + place y s
    by_cases z : s=0
    · simp only [place,ite_eq_left z,zero_add]
    by_cases h : s=1 ∨ s= -1
    · simp only [place,ite_eq_right z,ite_eq_left h]; rfl
    · simp only [place,ite_eq_right z,ite_eq_right h]; rfl
  map_smul' a x := by
    apply Subtype.ext
    funext s
    change place (a • x) s = a * place x s
    by_cases z : s=0
    · simp only [place,ite_eq_left z,mul_zero]
    by_cases h : s=1 ∨ s= -1
    · simp only [place,ite_eq_right z,ite_eq_left h]; rfl
    · simp only [place,ite_eq_right z,ite_eq_right h]; rfl

/-- Average each pair of opposite values using three as the inverse of two in the field. -/
def av : W →ₗ[F] (F × F) where
  toFun w := (3*(w.val 1+w.val (-1)),3*(w.val 2+w.val (-2)))
  map_add' w u := by
    apply Prod.ext
    · change 3*((w.val 1+u.val 1)+(w.val (-1)+u.val (-1))) =
        3*(w.val 1+w.val (-1))+3*(u.val 1+u.val (-1))
      ring
    · change 3*((w.val 2+u.val 2)+(w.val (-2)+u.val (-2))) =
        3*(w.val 2+w.val (-2))+3*(u.val 2+u.val (-2))
      ring
  map_smul' a w := by
    apply Prod.ext
    · change 3*(a*w.val 1+a*w.val (-1)) = a*(3*(w.val 1+w.val (-1)))
      ring
    · change 3*(a*w.val 2+a*w.val (-2)) = a*(3*(w.val 2+w.val (-2)))
      ring

private theorem sample (x : F × F) :
    place x 0 = 0 ∧ place x 1 = x.1 ∧ place x (-1) = x.1 ∧
      place x 2 = x.2 ∧ place x (-2) = x.2 :=
  (by decide : ∀ a b : F, place (a,b) 0 = 0 ∧ place (a,b) 1 = a ∧
    place (a,b) (-1) = a ∧ place (a,b) 2 = b ∧ place (a,b) (-2) = b) x.1 x.2

private theorem cases5 : ∀ s : F, s=0 ∨ s=1 ∨ s= -1 ∨ s=2 ∨ s= -2 := by decide

theorem recover (x : F × F) : av (put x) = x := by
  obtain ⟨_,a,b,c,d⟩ := sample x
  have h : ∀ a : F, 3*(a+a) = a := by decide
  change (3*(place x 1+place x (-1)),3*(place x 2+place x (-2))) = x
  rw [a,b,c,d,h,h]

theorem still (x : F × F) : back (put x) = put x := by
  obtain ⟨_,a,b,c,d⟩ := sample x
  apply Subtype.ext
  funext s
  change place x (-s) = place x s
  rcases cases5 s with h|h|h|h|h <;> simp only [h,neg_zero,neg_neg,a,b,c,d]

theorem mean (w : W) :
    put (av w) = (4:F)⁻¹ • (w + back w + back (back w) + back (back (back w))) := by
  have sum (a b : F) : (4:F)⁻¹*(a+b+a+b) = 3*(a+b) := by
    apply mul_left_cancel₀ (by decide : (4:F) ≠ 0)
    rw [← mul_assoc,mul_inv_cancel₀ (by decide : (4:F) ≠ 0),one_mul]
    exact (by decide : ∀ a b : F, a+b+a+b = 4*(3*(a+b))) a b
  obtain ⟨z,a,b,c,d⟩ := sample (av w)
  apply Subtype.ext
  funext s
  change place (av w) s = (4:F)⁻¹*(w.val s + w.val (-s) + w.val (-(-s)) + w.val (-(-(-s))))
  simp only [neg_neg,sum]
  rcases cases5 s with h|h|h|h|h
  · have h₀ : w.val 0 = 0 := w.property
    rw [h,neg_zero,h₀,z,zero_add,mul_zero]
  · rw [h,a]; rfl
  · rw [h,b,neg_neg,add_comm (w.val (-1))]; rfl
  · rw [h,c]; rfl
  · rw [h,d,neg_neg,add_comm (w.val (-2))]; rfl

/-- Row negation fixes the two pair averages and acts by −1 on every chosen direction. -/
@[expose]
def frame (L : Layout) : Frame L.val (F × F) where
  R := back
  put := put
  av := av
  weight _ := -1
  eigen k := by
    apply Subtype.ext
    funext s
    change (L.val k).val (-s) = (-1:F) * (L.val k).val s
    rw [neg_one_mul]
    exact (invariant_iff _).mp (L.property k) s
  kills k := by
    have h := (invariant_iff _).mp (L.property k)
    let p := (L.val k).val
    change (3*(p 1 + p (-1)),3*(p 2+p (-2))) = ((0:F),(0:F))
    change ∀ s, p (-s) = -p s at h
    rw [h 1,h 2,add_neg_cancel,add_neg_cancel,mul_zero]
  recover := recover
  still := still
  mean := mean

theorem actor_label (L : Layout) (d : F → W) (k s : F) :
    (actRows (frame L) d k).val s = (d k).val (-s) := rfl

theorem dimension (L : Layout) : finrank F ↥(Stationary (frame L)) = 6 := by
  have h := (comparison (frame L)).finrank_eq
  simp only [finrank_prod,CommSemiring.finrank_self] at h
  exact h.symm

theorem mass :
    Fintype.card Layout = 32 ∧
    (∑ L : Layout, (5:ℕ) ^ finrank F ↥(Stationary (frame L))) = 500000 := by
  have h : 32 * (5:ℕ)^6 = 500000 := by decide
  exact ⟨number,by
    simpa only [dimension,Finset.sum_const,Finset.card_univ,
        nsmul_eq_mul,number,Nat.cast_id] using h⟩

end Order25.RowIncidence.Geometry.Reversal
