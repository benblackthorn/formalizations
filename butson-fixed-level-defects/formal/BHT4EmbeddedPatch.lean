module

public import BHT4AmbientInverse
public import BHT4GermModel

public section

/- Transfer the operator-norm local inverse into the entrywise patch
   used for the actual matrix germs. The two ambient conversions are
   continuous linear maps, not an identification of norms. -/
namespace BHT4Block.Physical

open Filter
open scoped Topology Matrix.Norms.Operator

/-- Continuous real linear map reading a matrix as its array of complex entries. -/
private noncomputable def toEntries : Space →L[ℝ] Entries := by
  letI : FiniteDimensional ℝ Space := FiniteDimensional.trans ℝ ℂ Space
  let a : Space →ₗ[ℝ] Entries :=
    { toFun := flat
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact LinearMap.toContinuousLinearMap a

/-- Continuous real linear reconstruction of a matrix from its entries. -/
private noncomputable def ofEntries : Entries →L[ℝ] Space := by
  letI : FiniteDimensional ℝ Entries := FiniteDimensional.trans ℝ ℂ Entries
  let b : Entries →ₗ[ℝ] Space :=
    { toFun := fun x => Matrix.of x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact LinearMap.toContinuousLinearMap b

private theorem from_flat (U : Space) : ofEntries (flat U) = U := by
  apply flat_injective
  rfl

private theorem from_to (U : Space) : ofEntries (toEntries U) = U := from_flat U
private theorem to_from (x : Entries) : toEntries (ofEntries x) = x := rfl

theorem Ambient.patch {H : Subgroup Full} (P : Ambient H) :
    ∃ Q : Patch (carrier H) (axes H), ∀ v : axes H, Q.push v = (v : Space) := by
  let : FiniteDimensional ℝ Space := FiniteDimensional.trans ℝ ℂ Space
  obtain ⟨M,split⟩ := Submodule.exists_isCompl (axes H)
  let j : axes H →L[ℝ] Space := LinearMap.toContinuousLinearMap (axes H).subtype
  let p : Space →L[ℝ] axes H := LinearMap.toContinuousLinearMap
    ((axes H).projectionOnto M split)
  have pj (v : axes H) : p (j v) = v := Submodule.projectionOnto_apply_left split v
  have jp (U : Space) (h : U ∈ axes H) : j (p U) = U := by
    change ((axes H).projectionOnto M split U : Space) = U
    rw [Submodule.coe_projectionOnto_apply split U,
      Submodule.projection_apply_of_mem_left split h]
  let coord : Entries → axes H := fun x => p (P.coord (ofEntries x))
  let param : axes H → Entries := fun v => toEntries (P.param (j v))
  have one : coord (flat 1) = 0 := by
    change p (P.coord (ofEntries (flat 1))) = 0
    rw [from_flat, P.one, map_zero]
  have zero : param 0 = flat 1 := by
    change toEntries (P.param (j 0)) = flat 1
    rw [map_zero, P.zero]; rfl
  have dc : HasFDerivAt coord (p.comp ofEntries) (flat 1) := by
    have c : HasFDerivAt P.coord (ContinuousLinearMap.id ℝ Space)
        (ofEntries (flat 1)) := by
      rw [from_flat]
      exact P.dcoord.hasFDerivAt
    have cb : HasFDerivAt (P.coord ∘ ofEntries) ofEntries (flat 1) := by
      simpa only [ContinuousLinearMap.id_comp] using
        HasFDerivAt.comp (flat 1) c ofEntries.hasFDerivAt
    exact HasFDerivAt.comp (flat 1) p.hasFDerivAt cb
  have dp : HasFDerivAt param (toEntries.comp j) 0 := by
    have d : HasFDerivAt P.param (ContinuousLinearMap.id ℝ Space) (j 0) := by
      rw [map_zero]
      exact P.dparam.hasFDerivAt
    have dj : HasFDerivAt (P.param ∘ j) j 0 := by
      simpa only [ContinuousLinearMap.id_comp] using
        HasFDerivAt.comp (0 : axes H) d j.hasFDerivAt
    exact HasFDerivAt.comp (0 : axes H) toEntries.hasFDerivAt dj
  have lands : ∀ᶠ v in 𝓝 (0 : axes H), param v ∈ flat '' carrier H :=
    Eventually.of_forall fun v => ⟨P.param (j v),P.lands (j v) v.property,rfl⟩
  have left : coord ∘ param =ᶠ[𝓝 (0 : axes H)] id := by
    have near : Tendsto j (𝓝 (0 : axes H)) (𝓝 0) := by
      simpa only [map_zero] using j.continuous.tendsto (0 : axes H)
    refine (near.eventually P.left).mono ?_
    intro v back
    change p (P.coord (ofEntries (toEntries (P.param (j v))))) = v
    rw [from_to, back, pj]
  have right : ∀ᶠ x in 𝓝 (flat 1), x ∈ flat '' carrier H → param (coord x) = x := by
    have near : Tendsto ofEntries (𝓝 (flat 1)) (𝓝 1) := by
      simpa only [from_flat] using ofEntries.continuous.tendsto (flat 1)
    refine (near.eventually (P.detect.and P.right)).mono ?_
    intro x both hx
    have hit : ofEntries x ∈ carrier H := by
      obtain ⟨U,hU,rfl⟩ := hx
      rw [from_flat]
      exact hU
    change toEntries (P.param (j (p (P.coord (ofEntries x))))) = x
    rw [jp _ (both.1.mpr hit), both.2, to_from]
  let Q : Patch (carrier H) (axes H) :=
    ⟨coord,param,p.comp ofEntries,toEntries.comp j,one,zero,dc,dp,lands,left,right⟩
  refine ⟨Q,?_⟩
  intro v
  apply flat_injective
  rfl

theorem closed_patch (H : Subgroup Full) (hc : IsClosed (carrier H)) :
    ∃ Q : Patch (carrier H) (axes H), ∀ v : axes H, Q.push v = (v : Space) := by
  obtain ⟨P⟩ := ambient_exists H hc
  exact P.patch

theorem axes_eq_germs (H : Subgroup Full) (hc : IsClosed (carrier H)) :
    axes H = germs H := by
  obtain ⟨Q,push⟩ := closed_patch H hc
  apply le_antisymm
  · intro X hx
    have h := Q.push_mem ⟨X,hx⟩
    rw [push] at h
    exact h
  · intro X hx
    obtain ⟨x,b,m,d⟩ := mem_germs.mp hx
    let v : axes H := Q.read (flat X)
    have fixed : Q.push v = X := by
      apply flat_injective
      exact Q.fixes (γ := x) (X := X) b m d
    rw [push] at fixed
    rw [← fixed]
    exact v.property

theorem physical_axes (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5) :
    axes (G ζ hζ) = germs (G ζ hζ) ∧ axes (C ζ hζ) = germs (C ζ hζ) :=
  ⟨axes_eq_germs _ (G_closed ζ hζ),axes_eq_germs _ (C_closed ζ hζ)⟩

end BHT4Block.Physical
