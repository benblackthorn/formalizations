module

public import Order25ProfileFixedCokernel
public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Describe the phase kernel and lift the image of P − I to the original phase tables. -/

public section
noncomputable section
namespace Order25.RowIncidence.Geometry.CountAct.Physical

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open Module Offsets
open LegendrePairs.Order25.Lines.Orbit (Gamma Stable clock pack cut pack_onto)

/-- Key first, physical input second. The displayed phase table has the opposite order. -/
abbrev Slot := F × F
/-- Field values at all twenty-five pairs of fibre and row coordinates before taking classes. -/
abbrev Board := Slot → F

/-- Subtract the entry at row zero separately on each fibre of the board. -/
@[expose] def rawPack : Board →ₗ[F] (F → W) where
  toFun X := pack (fun k s => X (k,s))
  map_add' X Y := by
    funext k
    apply Subtype.ext
    funext s
    change (X (k,s)+Y (k,s))-(X (k,0)+Y (k,0)) =
      (X (k,s)-X (k,0))+(Y (k,s)-Y (k,0))
    ring
  map_smul' a X := by
    funext k
    apply Subtype.ext
    funext s
    change a*X (k,s)-a*X (k,0) = a*(X (k,s)-X (k,0))
    ring

theorem rawPack_onto : Function.Surjective rawPack := by
  intro d
  obtain ⟨X,hX⟩ := pack_onto d
  exact ⟨fun i => X i.1 i.2,hX⟩

/-- The lost coordinates are exactly the five independent column constants. -/
def constants : LinearMap.ker rawPack ≃ₗ[F] (F → F) where
  toFun X k := X.val (k,0)
  invFun b := ⟨fun i => b i.1,by
    rw [LinearMap.mem_ker]
    funext k
    apply Subtype.ext
    funext s
    exact sub_self (b k)⟩
  left_inv X := by
    apply Subtype.ext
    funext i
    have e := congrArg (fun d : F → W => (d i.1).val i.2)
      (LinearMap.mem_ker.mp X.property)
    change X.val i - X.val (i.1,0) = 0 at e
    exact (sub_eq_zero.mp e).symm
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem raw_dimensions :
    finrank F Board = 25 ∧ finrank F (LinearMap.ker rawPack) = 5 ∧
    finrank F (F → W) = 20 := by
  have h25 : finrank F Board = 25 := by
    rw [finrank_fintype_fun_eq_card, Fintype.card_prod, ZMod.card]
  have h5 : finrank F (LinearMap.ker rawPack) = 5 := by
    rw [constants.finrank_eq, finrank_fintype_fun_eq_card, ZMod.card]
  have h := rawPack.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr rawPack_onto, finrank_top, h5, h25] at h
  exact ⟨h25,h5,Nat.add_right_cancel (show finrank F (F → W)+5 = 20+5 from h)⟩

/-- Pull the board back by the affine map on fibres and the permutation of rows. -/
@[expose] def rawMove (g : Gamma) : Board →ₗ[F] Board where
  toFun X i := X (clock g i.1,g.1 i.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Anchor each fibre at zero and take the class modulo gauge for the given directions. -/
abbrev phase (L : Labels) : Board →ₗ[F] Space L := (Gauge L).mkQ.comp rawPack

theorem phase_onto (L : Labels) : Function.Surjective (phase L) :=
  (Gauge L).mkQ_surjective.comp rawPack_onto

/-- In the raw four-strip expression the last sign is positive. The coefficient
in the anchored relation therefore has the opposite sign. -/
theorem phase_kernel (L : Labels) (X : Board) :
    X ∈ LinearMap.ker (phase L) ↔ ∃ f b j h : F → F, ∀ k s,
      X (k,s) = f s + b k + k*j s + (L k).val s*h k := by
  rw [LinearMap.mem_ker, phase, LinearMap.comp_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero, relation]
  constructor
  · rintro ⟨f,j,h,e⟩
    refine ⟨f.val,fun k => X (k,0),j.val,fun k => -h k,?_⟩
    intro k s
    have v := congrArg (fun d : W => d.val s) (e k)
    change X (k,s)-X (k,0) = f.val s + k*j.val s - h k*(L k).val s at v
    calc
      X (k,s) = X (k,s) - X (k,0) + X (k,0) := (sub_add_cancel _ _).symm
      _ = _ := by rw [v]; ring
  · rintro ⟨f,b,j,h,e⟩
    refine ⟨cut f,cut j,fun k => -h k,?_⟩
    intro k
    apply Subtype.ext
    funext s
    change X (k,s)-X (k,0) = (f s-f 0)+k*(j s-j 0)-(-h k)*(L k).val s
    rw [e k s,e k 0,(L k).property.1]
    ring

/-- The actual pullback on raw slots intertwines the two differences.
No inversion of the order of the actor is used. -/
theorem commute (g : Gamma) (L : Labels) (hg : Stable g L) (X : Board) :
    phase L ((rawMove g - LinearMap.id : Board →ₗ[F] Board) X) =
      (fixedDescend g L hg - LinearMap.id : Space L →ₗ[F] Space L) (phase L X) := by
  rw [LinearMap.sub_apply, LinearMap.id_apply, map_sub,
    LinearMap.sub_apply, LinearMap.id_apply]
  exact congrArg (fun z => z - phase L X)
    (fixedDescend_pack g L hg (fun k s => X (k,s))).symm

theorem lifted_iff (g : Gamma) (L : Labels) (hg : Stable g L) (X : Board) :
    X ∈ (LinearMap.range (fixedDescend g L hg - LinearMap.id)).comap (phase L) ↔
      ∃ Y : Board,
          X - (rawMove g - LinearMap.id : Board →ₗ[F] Board) Y ∈ LinearMap.ker (phase L) := by
  rw [Submodule.mem_comap,LinearMap.mem_range]
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨Y,rfl⟩ := phase_onto L z
    refine ⟨Y,?_⟩
    rw [LinearMap.mem_ker,map_sub,commute g L hg Y,hz,sub_self]
  · rintro ⟨Y,hY⟩
    rw [LinearMap.mem_ker,map_sub,commute g L hg Y,sub_eq_zero] at hY
    exact ⟨phase L Y,hY.symm⟩

/-- Preimage of the difference range on the original labelled physical fibre. -/
theorem raw_preimage (g : Gamma) (L : Labels) (hg : Stable g L) :
    (LinearMap.range (fixedDescend g L hg - LinearMap.id)).comap (phase L) =
      LinearMap.ker (phase L) ⊔ LinearMap.range (rawMove g - LinearMap.id) := by
  apply le_antisymm
  · intro X hX
    obtain ⟨Y,hY⟩ := (lifted_iff g L hg X).mp hX
    have ht : (rawMove g - LinearMap.id : Board →ₗ[F] Board) Y ∈
        LinearMap.range (rawMove g - LinearMap.id) := ⟨Y,rfl⟩
    simpa only [sub_add_cancel] using Submodule.add_mem_sup hY ht
  · refine sup_le ?_ ?_
    · intro X hX
      rw [Submodule.mem_comap, LinearMap.mem_ker.mp hX]
      exact Submodule.zero_mem _
    · rintro X ⟨Y,rfl⟩
      exact ⟨phase L Y,(commute g L hg Y).symm⟩

end Order25.RowIncidence.Geometry.CountAct.Physical
end
