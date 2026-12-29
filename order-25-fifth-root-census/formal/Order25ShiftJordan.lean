module

public import Order25ShiftNormal
import Mathlib.Algebra.Module.Submodule.LinearMap

/-! Derive the fixed dimension and count for a nonzero fibre translation. -/

public section

noncomputable section
namespace Order25.RowIncidence.Geometry.Shift
attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact
open Offsets Module
open scoped Classical

variable (l : Line) (e : F)

/-- Pull back the anchored offsets along addition of e to the fibre coordinate. -/
@[expose]
def pull : (F → W) →ₗ[F] (F → W) where
  toFun d k := d (k+e)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem preserved (d : F → W) (h : d ∈ Gauge (Station l)) :
    pull e d ∈ Gauge (Station l) := by
  obtain ⟨a,b,hb⟩ := (projected l d).mp h
  apply (projected l _).mpr
  refine ⟨a+e • b,b,?_⟩
  intro k
  change project l (d (k+e)) = a + e • b + k • b
  rw [hb,add_smul]
  ac_rfl

/-- The fibre translation acting on offset classes for a constant direction. -/
@[expose]
def shift : Space (Station l) →ₗ[F] Space (Station l) :=
  descend (Station l) (pull e) (preserved l e)

/-- Offset classes invariant under translation by e when all directions agree. -/
abbrev Stationary := fixed (Station l) (shift l e)

/-- The mixed quotient carries one key block of length three with coefficients
in V. This does not use averaging over the translation. -/
theorem jordan_action (he : e ≠ 0) (x : V × V × V) :
    shift l e (model l e x) = model l e (jordan x) := by
  unfold shift
  rw [model_mk,model_mk,descend_mk,class_iff]
  refine ⟨0,e⁻¹ • x.1,?_⟩
  intro k
  change project l (panel e x (k+e)).val - project l (panel e (jordan x) k).val = _
  rw [section_v,section_v,transport e he,add_comm (panel e (jordan x) k),
    zero_add]
  exact add_sub_cancel_right (k • (e⁻¹ • x.1) : V) (panel e (jordan x) k)

theorem fixed_iff (he : e ≠ 0) (x : V × V × V) :
    model l e x ∈ Stationary l e ↔ x.2.1 = 0 ∧ x.2.2 = 0 := by
  change shift l e (model l e x) = model l e x ↔ _
  rw [jordan_action l e he]
  constructor
  · intro h
    have eq := (model_bijective l e he).1 h
    have a : x.1 + x.2.1 = x.1 := congrArg Prod.fst eq
    have b : x.2.1 + x.2.2 = x.2.1 := congrArg (fun y => y.2.1) eq
    exact ⟨add_left_cancel (a.trans (add_zero _).symm),
      add_left_cancel (b.trans (add_zero _).symm)⟩
  · rintro ⟨ha,hb⟩
    apply congrArg (model l e)
    change (x.1+x.2.1,x.2.1+x.2.2,x.2.2) = x
    rw [ha,hb,add_zero,add_zero]
    exact Prod.ext rfl (Prod.ext ha.symm hb.symm)

/-- Embed one normalized function as the first coefficient, with two zero components. -/
def headSlot : V →ₗ[F] V × V × V where
  toFun x := (x,0,0)
  map_add' x y := by
    change (x+y,(0:V),(0:V)) = (x+y,0+0,0+0)
    rw [add_zero]
  map_smul' a x := by
    change (a • x,(0:V),(0:V)) = (a • x,a • (0:V),a • (0:V))
    rw [smul_zero]

/-- For a nonzero shift the first coefficient alone parametrizes the fixed phase classes. -/
def leading (he : e ≠ 0) : V ≃ₗ[F] ↥(Stationary l e) := by
  let f := LinearMap.codRestrict (Stationary l e) ((model l e).comp headSlot)
    (fun x => (fixed_iff l e he (headSlot x)).mpr ⟨rfl,rfl⟩)
  apply LinearEquiv.ofBijective f
  constructor
  · intro x y h
    have u : model l e (headSlot x) = model l e (headSlot y) := congrArg Subtype.val h
    exact congrArg Prod.fst ((model_bijective l e he).1 u)
  · intro y
    obtain ⟨x,h⟩ := (model_bijective l e he).2 y.val
    have hx : model l e x ∈ Stationary l e := by rw [h]; exact y.property
    obtain ⟨a,b⟩ := (fixed_iff l e he x).mp hx
    have w : headSlot x.1 = x := Prod.ext rfl (Prod.ext a.symm b.symm)
    exact ⟨x.1,Subtype.ext ((congrArg (model l e) w).trans h)⟩

theorem dimension (he : e ≠ 0) : finrank F ↥(Stationary l e) = 3 :=
  (leading l e he).finrank_eq.symm.trans rank_slice

/-- One nonzero translation, at the original keys, before any actor multiplicity. -/
theorem mass (he : e ≠ 0) :
    Fintype.card (Stable e) = 6 ∧
      (∑ x : Stable e, (5:ℕ) ^ finrank F ↥(Stationary (x.val 0) e)) = 750 := by
  refine ⟨six e he,?_⟩
  have z (x : Stable e) : finrank F ↥(Stationary (x.val 0) e) = 3 :=
    dimension _ e he
  have h : 6 * (5:ℕ)^3 = 750 := by decide
  simpa only [z, Finset.sum_const, Finset.card_univ,nsmul_eq_mul,Nat.cast_id,six e he] using h

end Order25.RowIncidence.Geometry.Shift
