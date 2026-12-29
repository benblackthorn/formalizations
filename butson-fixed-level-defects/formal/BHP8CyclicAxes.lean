module

public import BHP8MirrorFrame
public import BHP8SecondFrame
public import BHP8RoutedAxes

public section

/- The single U uses its own frames. First.chart aligns D, and
   Second.chart aligns A after D; neither is substituted here. -/
noncomputable section
namespace Butson.EightMoment.PeakBridge.Cyclic
open Butson.EightMoment.Rotation
open Butson.EightMoment.Rotation.Circles

/-- Change Cartesian coordinates to align the second block with the untwisted axis. -/
def align (x : Point) : Point := (2*Second.u/3*x.1-x.2.1/3,x.2.1,x.2.2)
/-- Undo the alignment of the second rotation block. -/
def recover (x : Point) : Point := (Second.u/4*(3*x.1+x.2.1),x.2.1,x.2.2)

theorem recover_align (x : Point) : recover (align x) = x := by
  refine Prod.ext ?_ rfl
  simp only [recover,align]
  ring_nf
  rw [Second.uu]; ring

theorem align_recover (x : Point) : align (recover x) = x := by
  refine Prod.ext ?_ rfl
  simp only [recover,align]
  ring_nf
  rw [Second.uu]; ring

/-- Frame for the untwisted quarter-turn with axis parameter `1/3`. -/
def upright : Frame 0 (1/3) where
  xyz := ⟨align,recover,recover_align,align_recover⟩
  scale := 8/9
  det := 2*Second.u/3
  scale_ne := by norm_num
  det_ne := by
    have a : Second.u ≠ 0 := by
      intro h
      have k := Second.uu
      rw [h] at k
      norm_num at k
    exact div_ne_zero (mul_ne_zero (by norm_num) a) (by norm_num)
  metric x y := by
    change form 0 (1/3) (align x) (align y) = (8/9)*dot x y
    simp only [align,form,dot]
    ring_nf
    rw [Second.uu]; ring
  orientation x y z := by
    change volume (align x) (align y) (align z) = (2*Second.u/3)*volume x y z
    simp only [align,volume]
    ring

theorem first_axis (x : Point) :
    A (-2/3) (-1/5) (First.mirror.xyz x) = First.mirror.xyz (E (-2/3) First.s x) := by
  rw [First.other_letter,Frame.push_at]

theorem second_axis (x : Point) :
    A 0 (1/3) (upright.xyz x) = upright.xyz (E 0 1 x) := by
  change A 0 (1/3) (align x) = align (E 0 1 x)
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [A,turnA,align,E] <;> ring

variable {K L M R W J R₂ W₂ J₂ : Mat Cell}

theorem on_axes (d : Input K L M R W J R₂ W₂ J₂) :
    ∃ (T : Triple R ≃ₗ[ℂ] block K) (P : Triple R₂ ≃ₗ[ℂ] block L),
      (∀ (z : block R) (x : Point),
        U.mulVec (T (atom z (First.mirror.xyz x))).val =
          (T (atom z (First.mirror.xyz (E (-2/3) First.s x)))).val) ∧
      ∀ (z : block R₂) (x : Point),
        (-U).mulVec (P (atom z (upright.xyz x))).val =
          (P (atom z (upright.xyz (E 0 1 x)))).val := by
  obtain ⟨⟨_,T,p⟩,⟨_,P,b⟩⟩ := physical d
  refine ⟨T,P,?_,?_⟩
  · intro z x
    rw [← first_axis]
    exact (p z _).1
  · intro z x
    rw [← second_axis]
    exact (b z _).1

end Butson.EightMoment.PeakBridge.Cyclic
