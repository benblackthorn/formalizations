module

public import Order25CycleSpread
import Mathlib.LinearAlgebra.Quotient.Basic

/-! Descend the action on offsets to the quotient and describe the fixed classes. -/

public section

noncomputable section
namespace Order25.RowIncidence.Geometry.Offsets
attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact
open Cycles (v)

/-- The subspace of changes of anchored offsets induced by the shear for these labels. -/
abbrev Gauge (L : Labels) := LinearMap.range (shear (read L))
/-- Anchored phase offsets modulo the gauge subspace for the specified directions. -/
abbrev Space (L : Labels) := Q (read L)

theorem relation (L : Labels) (d : F → W) :
    d ∈ Gauge L ↔ ∃ (f g : W) (h : F → F), ∀ k, d k = f + k • g - h k • v (L k) := by
  have key (x : Data) (k : F) :
      shear (read L) x k = x.1.1 + k • x.1.2 - x.2 k • v (L k) := by
    apply Subtype.ext
    funext s
    change x.1.1.val s + k*x.1.2.val s - x.2 k * ray (read L) k s =
      x.1.1.val s + k*x.1.2.val s - x.2 k * (L k).val s
    rw [read_ray]
  rw [Gauge,LinearMap.mem_range]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x.1.1,x.1.2,x.2,key x⟩
  · rintro ⟨f,g,h,hd⟩
    exact ⟨((f,g),h),funext fun k => (key ((f,g),h) k).trans (hd k).symm⟩

theorem eq_mk (L : Labels) (d d' : F → W) :
    (Gauge L).mkQ d = (Gauge L).mkQ d' ↔ d-d' ∈ Gauge L := by
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]

/-- Pass a linear operator preserving the gauge subspace to the quotient of offsets. -/
def descend (L : Labels) (op : (F → W) →ₗ[F] (F → W))
    (ok : ∀ d, d ∈ Gauge L → op d ∈ Gauge L) : Space L →ₗ[F] Space L :=
  (Gauge L).liftQ ((Gauge L).mkQ.comp op) (by
    intro d hd
    rw [LinearMap.mem_ker,LinearMap.comp_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact ok d hd)

theorem descend_mk (L : Labels) (op : (F → W) →ₗ[F] (F → W))
    (ok : ∀ d, d ∈ Gauge L → op d ∈ Gauge L) (d : F → W) :
    descend L op ok ((Gauge L).mkQ d) = (Gauge L).mkQ (op d) := by
  unfold descend
  rw [Submodule.mkQ_apply,Submodule.liftQ_apply]; rfl

/-- The subspace of offset classes left unchanged by the given linear map. -/
@[expose]
def fixed (L : Labels) (T : Space L →ₗ[F] Space L) : Submodule F (Space L) where
  carrier := {x | T x = x}
  zero_mem' := map_zero T
  add_mem' := by
    intro x y hx hy
    exact (map_add T x y).trans (congrArg₂ (·+·) hx hy)
  smul_mem' := by
    intro a x hx
    exact (map_smul T a x).trans (congrArg (fun z => a • z) hx)

end Order25.RowIncidence.Geometry.Offsets
