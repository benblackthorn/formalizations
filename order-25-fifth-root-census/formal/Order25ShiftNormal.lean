module

public import Order25ShiftTriangle
import Mathlib.Algebra.Field.ZMod

/-! Parametrize phase classes by a normal form for the shift. -/

public section

noncomputable section
namespace Order25.RowIncidence.Geometry.Shift
attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact
open Offsets

section Pivot
variable {A : Type} [AddCommGroup A] [Module F A]
variable (e : F) (he : e ≠ 0)
include he

theorem affine_unique (x y : A × A × A) (a b : A)
    (h : ∀ k : F, panel e x k - panel e y k = a + k • b) : x = y := by
  have ha := h 0
  rw [(ends e he x).1,(ends e he y).1,sub_zero,zero_smul,add_zero] at ha
  have hb := h e
  rw [(ends e he x).2,(ends e he y).2,sub_zero,← ha,zero_add] at hb
  have vanish : b = 0 := by
    calc
      b = e⁻¹ • (e • b) := by rw [← mul_smul,inv_mul_cancel₀ he,one_smul]
      _ = 0 := by rw [← hb,smul_zero]
  refine distinguish e he x y fun k => sub_eq_zero.mp ?_
  rw [h,← ha,vanish,smul_zero,zero_add]

theorem affine_fit (d : F → A) :
    ∃ (x : A × A × A) (a b : A), ∀ k, d k - panel e x k = a + k • b := by
  let a := d 0
  let b := e⁻¹ • (d e-a)
  let z := fun k : F => d k - (a + k • b)
  have z₀ : z 0 = 0 := by
    change d 0 - (d 0 + (0:F) • b) = 0
    rw [zero_smul,add_zero,sub_self]
  have z₁ : z e = 0 := by
    change d e - (a + e • (e⁻¹ • (d e-a))) = 0
    rw [← mul_smul,mul_inv_cancel₀ he,one_smul,add_comm a,sub_add_cancel,sub_self]
  obtain ⟨x,h⟩ := fit e he z z₀ z₁
  refine ⟨x,a,b,fun k => ?_⟩
  rw [h]
  exact sub_sub_cancel _ _
end Pivot

variable (l : Line) (e : F)

/-- Regard functions vanishing at zero and one as anchored functions on each fibre. -/
@[expose]
def insertV : (F → V) →ₗ[F] (F → W) where
  toFun d k := (d k).val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Take the phase class of a binomial expansion with three normalized row functions. -/
def model : (V × V × V) →ₗ[F] Space (Station l) :=
  (Gauge (Station l)).mkQ.comp (insertV.comp (panel (A := V) e))

theorem model_mk (x : V × V × V) :
    model l e x = (Gauge (Station l)).mkQ (insertV (panel e x)) := by rfl

theorem class_iff (x y : F → W) :
    (Gauge (Station l)).mkQ x = (Gauge (Station l)).mkQ y ↔
      ∃ a b : V, ∀ k, project l (x k) - project l (y k) = a + k • b := by
  rw [eq_mk,projected]
  simp only [Pi.sub_apply,map_sub]

theorem model_bijective (he : e ≠ 0) : Function.Bijective (model l e) := by
  constructor
  · intro x y h
    rw [model_mk,model_mk,class_iff] at h
    obtain ⟨a,b,hab⟩ := h
    refine affine_unique e he x y a b ?_
    intro k
    have u := hab k
    change project l (panel e x k).val - project l (panel e y k).val = _ at u
    simpa only [section_v] using u
  · intro y
    obtain ⟨d,rfl⟩ := (Gauge (Station l)).mkQ_surjective y
    obtain ⟨x,a,b,h⟩ := affine_fit e he (fun k => project l (d k))
    refine ⟨x,Eq.symm ?_⟩
    rw [model_mk,class_iff]
    refine ⟨a,b,?_⟩
    intro k
    change project l (d k) - project l (panel e x k).val = _
    rw [section_v]
    exact h k

end Order25.RowIncidence.Geometry.Shift
