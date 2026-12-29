module

public import Order25RowOffsets
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Compute the rank on a slice by projecting relations on the five original fibres. -/

public section

noncomputable section
namespace Order25.RowIncidence.Geometry.Shift
attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact
open Module Offsets Cycles
open scoped Classical

/-- Place the same normalized direction on each of the five fibres. -/
abbrev Station (l : Line) : Labels := fun _ => l
/-- Assignments of directions unchanged after adding e to the fibre coordinate. -/
abbrev Stable (e : F) := {L : Labels // ∀ k, L (k+e) = L k}

private theorem cover : ∀ a k : F, a ≠ 0 →
    k = 0 ∨ k = a ∨ k = a+a ∨ k = (a+a)+a ∨ k = ((a+a)+a)+a := by decide

theorem sole {e : F} (he : e ≠ 0) (L : Stable e) (k : F) : L.val k = L.val 0 := by
  have a : L.val e = L.val 0 := by simpa only [zero_add] using L.property 0
  have b := (L.property e).trans a
  have c := (L.property (e+e)).trans b
  have d := (L.property ((e+e)+e)).trans c
  rcases cover e k he with h|h|h|h|h
  · rw [h]
  · rw [h,a]
  · rw [h,b]
  · rw [h,c]
  · rw [h,d]

/-- For nonzero e the direction at zero parametrizes all assignments fixed by the shift. -/
def catalog (e : F) (he : e ≠ 0) : Line ≃ Stable e where
  toFun l := ⟨Station l,fun _ => rfl⟩
  invFun L := L.val 0
  left_inv _ := rfl
  right_inv L := Subtype.ext (funext fun k => (sole he L k).symm)

theorem six (e : F) (he : e ≠ 0) : Fintype.card (Stable e) = 6 :=
  (Fintype.card_congr (catalog e he)).symm.trans sizes.2.2

/-- A single copy of W/L on its original 0,1-normalized coordinates. -/
@[expose]
def slice : Submodule F W where
  carrier := {w | w.val 1 = 0}
  zero_mem' := rfl
  add_mem' := by
    intro x y hx hy
    change x.val 1 = 0 at hx
    change y.val 1 = 0 at hy
    change x.val 1 + y.val 1 = 0
    rw [hx,hy,zero_add]
  smul_mem' := by
    intro a x hx
    change x.val 1 = 0 at hx
    change a*x.val 1 = 0
    rw [hx,mul_zero]

/-- Row functions on the field vanishing at both zero and one. -/
abbrev V := ↥slice

variable (l : Line)

/-- Subtract the value at one times the normalized direction to make the function vanish at one. -/
@[expose]
def project : W →ₗ[F] V where
  toFun x := ⟨x - x.val 1 • v l,by
    change x.val 1 - x.val 1 * (v l).val 1 = 0
    rw [v_one,mul_one,sub_self]⟩
  map_add' x y := by
    apply Subtype.ext
    apply Subtype.ext
    funext s
    change x.val s + y.val s - (x.val 1 + y.val 1) * (v l).val s =
      (x.val s - x.val 1 * (v l).val s) + (y.val s - y.val 1 * (v l).val s)
    ring
  map_smul' a x := by
    apply Subtype.ext
    apply Subtype.ext
    funext s
    change a*x.val s - (a*x.val 1) * (v l).val s = a*(x.val s - x.val 1 * (v l).val s)
    ring

theorem section_v (x : V) : project l x.val = x := by
  have h : x.val.val 1 = 0 := x.property
  apply Subtype.ext
  change x.val - x.val.val 1 • v l = x.val
  rw [h,zero_smul,sub_zero]

theorem kernel_v : project l (v l) = 0 := by
  apply Subtype.ext
  change v l - (v l).val 1 • v l = 0
  rw [v_one,one_smul,sub_self]

/-- Split off the multiple of the direction that agrees with the given function at one. -/
def splitLine : W ≃ₗ[F] (V × F) where
  toFun w := (project l w, w.val 1)
  invFun x := x.1.val + x.2 • v l
  left_inv w := sub_add_cancel w (w.val 1 • v l)
  right_inv x := by
    have h : x.1.val.val 1 = 0 := x.1.property
    apply Prod.ext
    · change project l (x.1.val + x.2 • v l) = x.1
      rw [map_add,map_smul,section_v,kernel_v,smul_zero,add_zero]
    · change x.1.val.val 1 + x.2 * (v l).val 1 = x.2
      rw [h,v_one,mul_one,zero_add]
  map_add' x y := Prod.ext (map_add (project l) x y) rfl
  map_smul' a x := Prod.ext (map_smul (project l) a x) rfl

theorem rank_slice : finrank F V = 3 := by
  let one : Line := ⟨Equiv.refl _,rfl,rfl⟩
  let : Module.Free F V := Module.Free.of_divisionRing F V
  have h := (splitLine one).finrank_eq
  rw [width,finrank_prod,CommSemiring.finrank_self] at h
  omega

/-- A relation on all five original keys iff the residual is affine in k. -/
theorem projected (d : F → W) :
    d ∈ Gauge (Station l) ↔ ∃ a b : V, ∀ k, project l (d k) = a + k • b := by
  rw [relation]
  constructor
  · rintro ⟨f,g,h,e⟩
    refine ⟨project l f,project l g,?_⟩
    intro k
    rw [e k,map_sub,map_add,map_smul,map_smul]
    change _ - h k • project l (v l) = _
    rw [kernel_v,smul_zero]
    exact sub_zero (project l f + k • project l g : V)
  · rintro ⟨a,b,h⟩
    refine ⟨a.val,b.val,fun k => -(d k).val 1,?_⟩
    intro k
    have z := congrArg Subtype.val (h k)
    change d k - (d k).val 1 • v l = a.val + k • b.val at z
    change d k = a.val + k • b.val - (-(d k).val 1) • v l
    rw [← z]
    have negv : (-(d k).val 1) • v l = -((d k).val 1 • v l) :=
      neg_smul ((d k).val 1) (v l)
    rw [negv]
    exact ((sub_neg_eq_add (d k - (d k).val 1 • v l) ((d k).val 1 • v l)).trans
      (sub_add_cancel (d k) ((d k).val 1 • v l))).symm

end Order25.RowIncidence.Geometry.Shift
