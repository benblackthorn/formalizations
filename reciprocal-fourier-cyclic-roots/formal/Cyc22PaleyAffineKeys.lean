module

public import Cyc22PaleyCount
import Mathlib.Data.Finset.Image
import Mathlib.Data.ZMod.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

/-- Residue part of the existing action, with the same translation
on both parity words of a shore. -/
@[expose] def siteAffine (g : C22OrbitMotion) (r : F) : F :=
  (g.1 : F)*r + g.2

theorem siteAffine_inj (g : C22OrbitMotion) : Function.Injective (siteAffine g) :=
  fun _ _ h => mul_left_cancel₀ (c22OrbitMotion_ne_zero g) (add_right_cancel h)

theorem siteAffine_onto (g : C22OrbitMotion) : Function.Surjective (siteAffine g) := by
  intro i
  refine ⟨(↑(g.1⁻¹) : F)*(i-g.2),?_⟩
  rw [siteAffine,Units.mul_inv_cancel_left,sub_add_cancel]

private theorem coord_match : ∀ s : Fin 2, ∀ r : F,
    c22OrbitResidue (c22ActualSiteAtCRT s r) = r ∧
    c22OrbitParity (c22ActualSiteAtCRT s r) = (s.val : ZMod 2) := by
  intro s r
  refine ⟨c22ActualSiteAtCRT_residue s r, ?_⟩
  apply ZMod.val_injective 2
  rw [c22OrbitParity, ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt s.isLt]
  exact congrArg (fun a : Fin 2 => a.val) (c22ActualSiteAtCRT_parity s r)

theorem move_crt (g : C22OrbitMotion) (p : ZMod 2) (s t : Fin 2)
    (hp : (s.val : ZMod 2) + p = (t.val : ZMod 2)) (r : F) :
    c22OrbitEmbed g p (c22ActualSiteAtCRT s r) =
      c22ActualSiteAtCRT t (siteAffine g r) := by
  change c22OrbitMoveSite g p (c22ActualSiteAtCRT s r) = _
  apply c22OrbitSite_ext
  · rw [c22OrbitMoveSite_residue,(coord_match s r).1,(coord_match t _).1,siteAffine]
  · rw [c22OrbitMoveSite_parity,(coord_match s r).2,(coord_match t _).2,hp]

theorem move_key_at (g : C22OrbitMotion) (p : ZMod 2) (s t : Fin 2)
    (hp : (s.val : ZMod 2) + p = (t.val : ZMod 2)) (U : Shore) (r : F) :
    siteAffine g r ∈ keys (c22OrbitMove g p U) t ↔ r ∈ keys U s := by
  rw [mem_keys,← move_crt g p s t hp,c22OrbitMove,Finset.mem_map',mem_keys]

theorem move_key (g : C22OrbitMotion) (p : ZMod 2) (s t : Fin 2)
    (hp : (s.val : ZMod 2) + p = (t.val : ZMod 2)) (U : Shore) :
    keys (c22OrbitMove g p U) t = (keys U s).image (siteAffine g) := by
  apply Finset.ext
  intro i
  obtain ⟨r,rfl⟩ := siteAffine_onto g i
  rw [move_key_at g p s t hp U r]
  constructor
  · exact Finset.mem_image_of_mem _
  · intro he
    obtain ⟨v,hv,h⟩ := Finset.mem_image.mp he
    exact siteAffine_inj g h ▸ hv

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
