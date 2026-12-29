module

public import Cyc22ZeroRepeatSkewSupportGather
public import Cyc22BandEightSkewAdmissibility
public import Cyc22SquareNullity

import Mathlib.Data.Fintype.Sets

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows
local notation "keyResidue" => AdjFold.Twelve.residue

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open AdjFold.Twelve (opp opp_ne parity residue site site_of_coord
 parity_site residue_site key_read)
open AdjFold.Twelve.DoubleIndex (fork)
open Legendre.Kary.Signed.C22PrimeNewton (primeFact)
open RF.CyclicRootRoles.At22.SkewPositive
attribute [local instance] primeFact
attribute [local irreducible] skewNecessaryMasks

private theorem affine_complement (S : Finset K) (o r : K) (hr : r ≠ 0) :
    (S.image (fun x => o+r*x))ᶜ = (Sᶜ).image (fun x => o+r*x) := by
  classical
  let f := fun x : K => o+r*x
  have hi : Function.Injective f := fun _ _ e => mul_left_cancel₀ hr (add_left_cancel e)
  have hs (y : K) : ∃ x, f x = y := by
    refine ⟨(y-o)/r,?_⟩
    dsimp [f]
    field_simp [hr]; ring
  ext y
  obtain ⟨x,rfl⟩ := hs y
  constructor
  · intro hx
    refine Finset.mem_image_of_mem f (Finset.mem_compl.mpr ?_)
    exact fun hx' => Finset.mem_compl.mp hx (Finset.mem_image_of_mem f hx')
  · rintro hx
    obtain ⟨z,hz,e⟩ := Finset.mem_image.mp hx
    have := hi e
    subst z
    apply Finset.mem_compl.mpr
    intro contra
    obtain ⟨zz,hzz,ee⟩ := Finset.mem_image.mp contra
    exact Finset.mem_compl.mp hz ((hi ee) ▸ hzz)

private theorem native_major_powers : standardSkewRowᶜ =
    majorityPowers.image (fun d : ℕ => (2 : K)*((d : K)-3)) := by decide

private theorem native_minor_powers (t : Fin 3) : {skewHalfGap t,-skewHalfGap t} =
    ({(lowPower t).val,highPower t} : Finset ℕ).image (fun d : ℕ => (2 : K)*((d : K)-3)) := by
  fin_cases t <;> decide

private theorem major_affine (o r : K) (hr : r ≠ 0) : (skewRowOmit o r)ᶜ =
    majorityPowers.image (fun d : ℕ => (o-3*(2*r))+(2*r)*(d : K)) := by
  rw [skewRowOmit,affine_complement _ o r hr,native_major_powers,Finset.image_image]
  congr 1
  funext d
  dsimp
  ring

private theorem minor_affine (t : Fin 3) (o r : K) : skewRowY t o r =
    ({(lowPower t).val,highPower t} : Finset ℕ).image
      (fun d : ℕ => (o-3*(2*r))+(2*r)*(d : K)) := by
  have first : skewRowY t o r =
      ({skewHalfGap t,-skewHalfGap t} : Finset K).image (fun x => o+r*x) := by
    simp [skewRowY,mul_neg,sub_eq_add_neg]
  rw [first,native_minor_powers,Finset.image_image]
  congr 1
  funext d
  dsimp
  ring

/-- Tagged original row listing. Each normalized exponent is put back on its
actual parity site, using the original affine row origin and scale. -/
private noncomputable def originalSkewRowOrder
    (t : Fin 3) (α : Fin 2) (o : K) (j : Fin 5) :
    (↥majorityPowers ⊕ ↥({(lowPower t).val,highPower t} : Finset ℕ)) ≃
      ↥(skewRowShore t (α,o,j)) := by
  classical
  let A := majorityPowers
  let B : Finset ℕ := {(lowPower t).val,highPower t}
  let S := skewRowShore t (α,o,j)
  let r := canonicalSkewStep j
  let scale : K := 2*r
  let f : ℕ → K := fun d => (o-3*scale)+scale*(d : K)
  have hr := canonicalSkewStep_nonzero j
  have hscale : scale ≠ 0 := mul_ne_zero (by decide) hr
  have fa : keys S α = A.image f := by rw [skewRow_major_read,major_affine _ _ hr]
  have fb : keys S (opp α) = B.image f := by
    rw [skewRow_minor_read _ _ _ _ _ (opp_ne α),minor_affine]
  let map : (↥A ⊕ ↥B) → ↥S := fun d =>
    match d with
    | .inl d => ⟨site α (f d.val),mem_keys.mp (fa.symm ▸ Finset.mem_image_of_mem f d.property)⟩
    | .inr d => ⟨site (opp α) (f d.val),
        mem_keys.mp (fb.symm ▸ Finset.mem_image_of_mem f d.property)⟩
  have smallA : ∀ d : ↥A, d.val < 11 := by decide
  have smallB : ∀ d : ↥B, d.val < 11 := by fin_cases t <;> decide
  have within {a b : ℕ} (ha : a < 11) (hb : b < 11) (e : f a = f b) : a = b := by
    have eq := mul_left_cancel₀ hscale (add_left_cancel e)
    simpa only [ZMod.val_natCast_of_lt ha,ZMod.val_natCast_of_lt hb] using congrArg ZMod.val eq
  refine Equiv.ofBijective map ⟨?_,?_⟩
  · rintro (a | a) (b | b) e
    · apply congrArg Sum.inl
      apply Subtype.ext
      apply within (smallA a) (smallA b)
      simpa [map,residue_site] using congrArg (fun x : ↥S => keyResidue x.val) e
    · have ne := (opp_ne α).symm
      exact (ne (by simpa [map,parity_site] using congrArg (fun x : ↥S => parity x.val) e)).elim
    · have ne := opp_ne α
      exact (ne (by simpa [map,parity_site] using congrArg (fun x : ↥S => parity x.val) e)).elim
    · apply congrArg Sum.inr
      apply Subtype.ext
      apply within (smallB a) (smallB b)
      simpa [map,residue_site] using congrArg (fun x : ↥S => keyResidue x.val) e
  · intro i
    have hm := key_read i
    rcases fork (parity i.val) α with he | he
    · rw [he,fa] at hm
      obtain ⟨d,hd,rd⟩ := Finset.mem_image.mp hm
      refine ⟨.inl ⟨d,hd⟩,Subtype.ext ?_⟩
      change site α (f d) = i.val
      rw [rd]
      exact (congrArg (fun b => site b (keyResidue i.val)) he.symm).trans
        (site_of_coord i.val)
    · rw [he,fb] at hm
      obtain ⟨d,hd,rd⟩ := Finset.mem_image.mp hm
      refine ⟨.inr ⟨d,hd⟩,Subtype.ext ?_⟩
      change site (opp α) (f d) = i.val
      rw [rd]
      exact (congrArg (fun b => site b (keyResidue i.val)) he.symm).trans
        (site_of_coord i.val)

private theorem actual_chart_rank
    (q : C22ProjectiveRoot) (t : Fin 3) (α β : Fin 2)
    (oR oC : K) (j : Fin 5) (m : SkewScale) :
    (c22OrderedFourierMinor q (skewRowShore t (α,oR,j)) (skewColumnShore (t,β,oC,m))).rank <
      (skewRowShore t (α,oR,j)).card := by
  classical
  let U := skewRowShore t (α,oR,j)
  let V := skewColumnShore (t,β,oC,m)
  let scale : K := 2*canonicalSkewStep j
  let shift := oR-3*scale
  let e := originalSkewRowOrder t α oR j
  let c : ↥V → K := fun k => (keyResidue k.val-oC)/m.val
  have hu : scale*m.val ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by decide) (canonicalSkewStep_nonzero j)) m.property
  have col (k : ↥V) : keyResidue k.val = oC+m.val*c k := by
    dsimp [c]
    field_simp [m.property]; ring
  have major (k : ↥V) (hk : parity k.val = β) : c k ∈ skewCChart t := by
    have native := key_read k
    rw [hk,skewColumn_major_read,skewColumnMajor] at native
    obtain ⟨x,hx,eq⟩ := Finset.mem_image.mp native
    have same : c k = x := by dsimp [c]; rw [← eq]; field_simp [m.property]; ring
    rwa [same]
  have minor (k : ↥V) (hk : parity k.val ≠ β) : c k ∈ skewNChart t := by
    have native := key_read k
    rw [skewColumn_minor_read _ _ _ _ _ hk,skewColumnMinor] at native
    obtain ⟨x,hx,eq⟩ := Finset.mem_image.mp native
    have same : c k = x := by dsimp [c]; rw [← eq]; field_simp [m.property]; ring
    rwa [same]
  apply original_rank_drop_of_polynomials q U V α β shift oC scale m.val t hu e.symm
    ?_ ?_ ?_ ?_ c col major minor
  · intro d
    change parity (site α _) = α
    exact parity_site _ _
  · intro d
    change parity (site (opp α) _) = opp α
    exact parity_site _ _
  · intro d
    change keyResidue (site α (shift+scale*(d.val : K))) = _
    exact residue_site _ _
  · intro d
    change keyResidue (site (opp α) (shift+scale*(d.val : K))) = _
    exact residue_site _ _

/-- True same-q positivity of every native G/H/J chart. The strict rank
drop and both original Fits are supplied by separate proof routes. -/
theorem skewNecessaryMaskOf_positive (q : C22ProjectiveRoot) (p : SkewMaskParam) :
    skewNecessaryMaskOf p ∈ positiveSites q 8 8 := by
  obtain ⟨hshape,hFit,hshapeSwap,hFitSwap,_,_,_,_⟩ := skewNecessaryMaskOf_admissible p
  rcases p with ⟨⟨t,β,oC,m⟩,⟨α,oR,j⟩⟩
  have hr := actual_chart_rank q t α β oR oC j m
  have hLoss : 0 < loss q (sites (skewNecessaryMaskOf ((t,β,oC,m),(α,oR,j)))) := by
    rw [loss_sites]
    change 0 < ((skewRowShore t (α,oR,j)).card : ℤ) -
      ((c22OrderedFourierMinor q (skewRowShore t (α,oR,j)) (skewColumnShore (t,β,oC,m))).rank : ℤ)
    omega
  rw [positiveSites,Finset.mem_filter]
  exact ⟨hshape,hFit,hLoss⟩

/-- Exact same-q set inclusion: canonical chart parameters are first decoded
to their original masks, not counted as if positivity were automatic. -/
theorem skewNecessaryMasks_subset_positive (q : C22ProjectiveRoot) :
    skewNecessaryMasks ⊆ positiveSites q 8 8 := by
  intro T hT
  rw [skewNecessaryMasks,mem_image_univ_iff_mem_range,Set.mem_range] at hT
  obtain ⟨p,rfl⟩ := hT
  exact skewNecessaryMaskOf_positive q p

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows
