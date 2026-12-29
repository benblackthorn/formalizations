module

import Cyc22EraseBaseChange
public import Cyc22EraseDerivStep

public section

/- Descend to the actual twice-quotiented graph and then its
   special fibre. The raw polynomial evaluation is not itself a Site. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Transfer
open scoped BigOperators Classical

variable {q : ℂ} {k : ↥(roster q)} {h w a : G → ℂ}

/-- Homomorphism from chart polynomials to the base-zero special fibre. -/
abbrev project (c : Choice q k h w) : Poly →ₐ[ℂ] special c :=
  (specialize (base c)).comp (intoAfter c)

theorem cover (c : Choice q k h w) (z : special c) : ∃ u, project c u = z := by
  obtain ⟨u,hu⟩ := onto c (repSpecial (base c) z)
  refine ⟨u,?_⟩
  change specialize (base c) (intoAfter c u) = z
  rw [hu,repSpecial_eq]

/-- Chosen polynomial representative of an element in the special fibre. -/
@[expose] def representative (c : Choice q k h w) (z : special c) : Poly :=
  Classical.choose (cover c z)

theorem chosen (c : Choice q k h w) (z : special c) :
    project c (representative c z) = z :=
  Classical.choose_spec (cover c z)

/-- Evaluation at the marked point using the chosen polynomial representative. -/
@[expose] def value (c : Choice q k h w) (z : special c) := pt q h w (representative c z)

variable {c : Choice q k h w}

theorem Tangent.kernel (v : Tangent c) (m : Marks q k h w)
    (hq : IsPrimitiveRoot q 22) (f : Poly) (hf : project c f = 0) : pt q h w f = 0 := by
  obtain ⟨y,hy⟩ := multiple_of_zero (base c) (intoAfter c f) hf
  obtain ⟨u,hu⟩ := onto c y
  have eqn : intoAfter c (f - vs*u) = 0 := by
    rw [map_sub,map_mul,hu,hy]
    exact sub_self _
  have z := v.annihilates m hq _ eqn
  rw [map_sub,map_mul,pt_s q h w,zero_mul,sub_zero] at z
  exact z

theorem Tangent.read (v : Tangent c) (m : Marks q k h w)
    (hq : IsPrimitiveRoot q 22) (f : Poly) : value c (project c f) = pt q h w f := by
  have hx : project c (representative c (project c f) - f) = 0 := by
    rw [map_sub,chosen,sub_self]
  have e := v.kernel m hq _ hx
  rw [map_sub,sub_eq_zero] at e
  exact e

/-- Residue homomorphism defined by evaluating polynomial representatives. -/
@[expose] def Tangent.residue (v : Tangent c) (m : Marks q k h w)
    (hq : IsPrimitiveRoot q 22) : special c →ₐ[ℂ] ℂ where
  toFun := value c
  map_zero' := by rw [← map_zero (project c),v.read m hq,map_zero]
  map_one' := by rw [← map_one (project c),v.read m hq,map_one]
  map_add' x y := by
    obtain ⟨s,rfl⟩ := cover c x
    obtain ⟨t,rfl⟩ := cover c y
    rw [← map_add,v.read m hq,v.read m hq,v.read m hq,map_add]
  map_mul' x y := by
    obtain ⟨s,rfl⟩ := cover c x
    obtain ⟨t,rfl⟩ := cover c y
    rw [← map_mul,v.read m hq,v.read m hq,v.read m hq,map_mul]
  commutes' b := by
    rw [← (project c).commutes,v.read m hq,(pt q h w).commutes]

theorem Tangent.site (v : Tangent c) (m : Marks q k h w)
    (hq : IsPrimitiveRoot q 22) : Site c (v.residue m hq) where
  markR := (v.read m hq vr).trans (pt_r q h w)
  markX i := (v.read m hq (Xv i)).trans (pt_x q h w i)
  markD i := (v.read m hq (Dv i)).trans (pt_d q h w i)
  markU j := (v.read m hq (Uv j)).trans (pt_u q h w j)
  timeSet := m.time
  freqSet := m.freq

theorem Tangent.exists_site (v : Tangent c) (m : Marks q k h w)
    (hq : IsPrimitiveRoot q 22) : ∃ p : special c →ₐ[ℂ] ℂ, Site c p :=
  ⟨v.residue m hq,v.site m hq⟩

end Cyc22.LengthInterface.Erasure.Moving.Patch.Transfer
end
