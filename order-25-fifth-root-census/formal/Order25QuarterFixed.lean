module

import Mathlib.LinearAlgebra.Dimension.Constructions

public import Order25QuarterLines
public import Order25TameRow
import Mathlib.Algebra.Field.ZMod

/-! Compute the fixed phase dimension and contribution for a quarter turn. -/

public section

noncomputable section
namespace Order25.RowIncidence.Geometry.Quarter
attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact
open Module TameRow
open scoped Classical

/-- Extend a scalar to an anchored function constant on all four nonzero elements. -/
def put : F →ₗ[F] W where
  toFun x := ⟨fun s => if s=0 then 0 else x,by
    change (if (0:F)=0 then (0:F) else x) = 0
    rw [ite_eq_left rfl]⟩
  map_add' x y := by
    apply Subtype.ext
    funext s
    change (if s=0 then 0 else x+y) = (if s=0 then 0 else x) + (if s=0 then 0 else y)
    by_cases h : s=0
    · rw [ite_eq_left h,ite_eq_left h,ite_eq_left h,zero_add]
    · rw [ite_eq_right h,ite_eq_right h,ite_eq_right h]
  map_smul' a x := by
    apply Subtype.ext
    funext s
    change (if s=0 then 0 else a*x) = a * (if s=0 then 0 else x)
    by_cases h : s=0
    · rw [ite_eq_left h,ite_eq_left h,mul_zero]
    · rw [ite_eq_right h,ite_eq_right h]

/-- Average over the four nonzero row labels, the single nontrivial orbit of the multiplier. -/
def av : W →ₗ[F] F where
  toFun w := (4:F)⁻¹ * (w.val 1+w.val (-1)+w.val 2+w.val (-2))
  map_add' w u := by
    change (4:F)⁻¹*((w.val 1+u.val 1)+(w.val (-1)+u.val (-1))+
        (w.val 2+u.val 2)+(w.val (-2)+u.val (-2))) =
      (4:F)⁻¹*(w.val 1+w.val (-1)+w.val 2+w.val (-2)) +
        (4:F)⁻¹*(u.val 1+u.val (-1)+u.val 2+u.val (-2))
    ring
  map_smul' a w := by
    change (4:F)⁻¹*(a*w.val 1+a*w.val (-1)+a*w.val 2+a*w.val (-2)) =
      a*((4:F)⁻¹*(w.val 1+w.val (-1)+w.val 2+w.val (-2)))
    ring

theorem nonzero (x s : F) (h : s ≠ 0) : (put x).val s = x := ite_eq_right h

theorem recover (x : F) : av (put x) = x := by
  let f := (put x).val
  change (4:F)⁻¹*(f 1+f (-1)+f 2+f (-2)) = x
  have v (s : F) (h : s ≠ 0) : f s = x := nonzero x s h
  rw [v 1 (by decide),v (-1) (by decide),v 2 (by decide),v (-2) (by decide)]
  rw [show x+x+x+x = (4:F)*x by ring,← mul_assoc,inv_mul_cancel₀ (by decide : (4:F) ≠ 0),one_mul]

variable (m : Mult)

/-- Pull an anchored function back by multiplication of the row coordinate by m. -/
@[expose]
def back : W →ₗ[F] W where
  toFun w := ⟨fun s => w.val (m.val*s),by
    change w.val (m.val*0) = 0
    rw [mul_zero]
    exact w.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem still (x : F) : back m (put x) = put x := by
  apply Subtype.ext
  funext s
  change (put x).val (m.val*s) = (put x).val s
  by_cases z : s=0
  · rw [z,mul_zero]
  have nz : m.val ≠ 0 := (by decide : ∀ q : F, q=2 ∨ q=3 → q ≠ 0) _ m.property
  rw [nonzero _ _ (mul_ne_zero nz z),nonzero _ _ z]

private def Adjacent (s t : F) : Prop :=
  ((s=1 ∨ s= -1) ∧ (t=2 ∨ t= -2)) ∨ ((s=2 ∨ s= -2) ∧ (t=1 ∨ t= -1))

private theorem adjacent (s : F) (hs : s ≠ 0) : Adjacent s (m.val*s) :=
  (by unfold Adjacent; decide : ∀ q x : F, q=2 ∨ q=3 → x ≠ 0 → Adjacent x (q*x))
    m.val s m.property hs

private theorem sweep (f : F → F) (s t : F) (h : Adjacent s t) :
    f 1 + f (-1) + f 2 + f (-2) = f s + f t + f (-s) + f (-t) := by
  unfold Adjacent at h
  rcases h with ⟨a|a,b|b⟩ | ⟨a|a,b|b⟩ <;> simp only [a,b,neg_neg] <;> ac_rfl

theorem mean (w : W) : put (av w) = (4:F)⁻¹ •
    (w + back m w + back m (back m w) + back m (back m (back m w))) := by
  apply Subtype.ext
  funext s
  change (put (av w)).val s = (4:F)⁻¹*(w.val s + w.val (m.val*s) +
    w.val (m.val*(m.val*s)) + w.val (m.val*(m.val*(m.val*s))))
  rw [square m s,mul_neg]
  by_cases h : s=0
  · have h₀ : w.val 0 = 0 := w.property
    have p₀ : (put (av w)).val 0 = 0 := (put (av w)).property
    simp only [h,p₀,mul_zero,neg_zero,h₀,zero_add]
  rw [nonzero _ _ h]
  exact congrArg (fun a : F => (4:F)⁻¹*a) (sweep w.val s (m.val*s) (adjacent m s h))

/-- Scaling by m fixes the mean on nonzero rows and acts by a scalar on each direction. -/
@[expose]
def frame (L : Layout m) : Frame L.val F where
  R := back m
  put := put
  av := av
  weight k := weight m (Reversal.bit (L.val k))
  eigen k := by
    apply Subtype.ext
    funext s
    exact eigen m (L.val k) ((invariant_iff m _).mp (L.property k)) s
  kills k := by
    let p := (L.val k).val
    have h : ∀ s, p (-s) = -p s := (invariant_iff m _).mp (L.property k)
    change (4:F)⁻¹*(p 1 + p (-1) + p 2 + p (-2)) = (0:F)
    rw [h 1,h 2,add_neg_cancel,zero_add,add_neg_cancel,mul_zero]
  recover := recover
  still := still m
  mean := mean m

theorem actor_label (L : Layout m) (d : F → W) (k s : F) :
    (actRows (frame m L) d k).val s = (d k).val (m.val*s) := rfl

theorem dimension (L : Layout m) : finrank F ↥(Stationary (frame m L)) = 3 := by
  have h := (comparison (frame m L)).finrank_eq
  simp only [finrank_prod,CommSemiring.finrank_self] at h
  exact h.symm

theorem mass :
    Fintype.card (Layout m) = 32 ∧
    (∑ L : Layout m, (5:ℕ) ^ finrank F ↥(Stationary (frame m L))) = 4000 := by
  have h : 32 * (5:ℕ)^3 = 4000 := by decide
  exact ⟨number m,by
    simpa only [dimension,Finset.sum_const,Finset.card_univ,
        nsmul_eq_mul,number,Nat.cast_id] using h⟩

end Order25.RowIncidence.Geometry.Quarter
