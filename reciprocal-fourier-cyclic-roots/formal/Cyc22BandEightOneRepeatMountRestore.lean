module

import Cyc22PaleyBandEightHighRays
import Cyc22PaleyFourRadius
public import Cyc22BandEightOneRepeatMountParameters
import Cyc22W8DisjointActualAccepted

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.SevenSix
  renaming ray → halfGapRep_sign

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
  renaming fourRay → halfGapRep

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat

open AdjFold.Twelve (opp)
open ZeroRepeat (omittedCols)

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

private theorem normalize_bijective {l r : K} (e : l ≠ r) :
    Function.Bijective (oneRepeatEndpointNormalize l r) := by
  refine ⟨oneRepeatEndpointNormalize_inj e,?_⟩
  intro x
  let b := (r-l)/2
  have bn : b ≠ 0 := div_ne_zero (sub_ne_zero.mpr e.symm) (by decide)
  refine ⟨(l+r)/2+b*x,?_⟩
  change ((l+r)/2+b*x-(l+r)/2)/b = x
  apply (div_eq_iff bn).mpr
  ring

private theorem mount_restore (S : Finset K) {l r : K} (e : l ≠ r)
    (b : Fin 5) (neg : Bool)
    (scale : (r-l)/2 = applyKeySign neg (halfGapRep b)) :
    (((S.image (oneRepeatEndpointNormalize l r)).image (applyKeySign neg)).image
      (mountRepeatAffine ((l+r)/2) b)) = S := by
  have bn : (r-l)/2 ≠ 0 := div_ne_zero (sub_ne_zero.mpr e.symm) (by decide)
  have read (x : K) :
      mountRepeatAffine ((l+r)/2) b (applyKeySign neg (oneRepeatEndpointNormalize l r x)) =
        x := by
    unfold mountRepeatAffine oneRepeatEndpointNormalize
    have key : halfGapRep b * applyKeySign neg ((x-(l+r)/2)/((r-l)/2)) =
        ((r-l)/2)*((x-(l+r)/2)/((r-l)/2)) := by
      calc
        _ = applyKeySign neg (halfGapRep b)*((x-(l+r)/2)/((r-l)/2)) := by
          cases neg <;> simp [applyKeySign,neg_mul,mul_neg]
        _ = _ := by rw [← scale]
    rw [key]
    rw [mul_comm ((r-l)/2),div_mul_cancel₀ _ bn]
    ring
  rw [Finset.image_image,Finset.image_image]
  have f : (mountRepeatAffine ((l+r)/2) b ∘ applyKeySign neg) ∘
      oneRepeatEndpointNormalize l r = id := funext read
  rw [f,Finset.image_id]

/-- Chart-table independent exact mounting receiver. Factoring this step
keeps each physical family on its own normalized necessity data. -/
theorem NativeLabels.in_mounted_chart_image_of
    {U V : Shore} {α β : Fin 2} {h : K} (L : NativeLabels U V α β h)
    (shared : keys V β ∩ keys V (opp β) = {h})
    (charts : Finset OneRepeatNormalizedChart)
    (acceptedChart :
      let R := oneRepeatEndpointNormalize (L.y 0).val (L.y 1).val
      let T := oneRepeatEndpointNormalize (L.e 0).val (L.e 1).val
      (⟨((keys U α)ᶜ).image R,T h,
        (omittedCols (keys V β) (keys V (opp β))).image T⟩ :
        OneRepeatNormalizedChart) ∈ charts)
    (stableSigns : ∀ r c : Bool, ∀ A ∈ charts, signedNormalizedChart r c A ∈ charts) :
    (U,V) ∈ (charts.product (Finset.univ : Finset OneRepeatMountParameters)).image
      mountOneRepeatChart := by
  classical
  let X := keys U α
  let Y := keys U (opp α)
  let C₀ := keys V β
  let N₀ := keys V (opp β)
  let H := omittedCols C₀ N₀
  let l := (L.y 0).val
  let r := (L.y 1).val
  let s := (L.e 0).val
  let t := (L.e 1).val
  let R := oneRepeatEndpointNormalize l r
  let T := oneRepeatEndpointNormalize s t
  let δ := (l+r)/2
  let c := (s+t)/2
  let A : OneRepeatNormalizedChart := ⟨(Xᶜ).image R,T h,H.image T⟩
  have rBij : Function.Bijective R := normalize_bijective L.distinctY
  have tBij : Function.Bijective T := normalize_bijective L.distinctE
  have hr : (r-l)/2 ≠ 0 := div_ne_zero (sub_ne_zero.mpr L.distinctY.symm) (by decide)
  have ht : (t-s)/2 ≠ 0 := div_ne_zero (sub_ne_zero.mpr L.distinctE.symm) (by decide)
  have canonical (u : K) (nz : u ≠ 0) :
      ∃ j : Fin 5, ∃ p : Bool, u = applyKeySign p (halfGapRep j) := by
    obtain ⟨j,eq | eq⟩ := halfGapRep_sign nz
    · exact ⟨j,false,eq⟩
    · exact ⟨j,true,eq⟩
  obtain ⟨b,p,hb⟩ := canonical _ hr
  obtain ⟨d,p',hd⟩ := canonical _ ht
  have accepted : A ∈ charts := acceptedChart
  let B := signedNormalizedChart p p' A
  have inB : B ∈ charts := stableSigns p p' A accepted
  have rn : R l = -1 ∧ R r = 1 := oneRepeatEndpointNormalize_ends L.distinctY
  have cn : T s = -1 ∧ T t = 1 := oneRepeatEndpointNormalize_ends L.distinctE
  have Yn : Y.image R = {-1,1} := by
    rw [show Y = {l,r} from L.short,Finset.image_insert,Finset.image_singleton,rn.1,rn.2]
  have Zn : X.image R = A.Zᶜ := by
    change X.image R = ((Xᶜ).image R)ᶜ
    rw [image_compl_bijective _ rBij,compl_compl]
  have hN : h ∈ N₀ :=
    (Finset.mem_inter.mp (show h ∈ C₀ ∩ N₀ by rw [shared]; simp)).2
  have Nn : N₀.image T = A.N := by
    have read : N₀ = insert h ({s,t} : Finset K) := by
      rw [← L.exclusive,Finset.insert_erase hN]
    rw [read,Finset.image_insert,Finset.image_insert,Finset.image_singleton,cn.1,cn.2]; rfl
  have common : C₀.image T ∩ N₀.image T = {T h} := by
    rw [← Finset.image_inter C₀ N₀ tBij.injective,shared,Finset.image_singleton]
  have missing : A.H = (C₀.image T ∪ N₀.image T)ᶜ := by
    change ((C₀ ∪ N₀)ᶜ).image T = _
    rw [image_compl_bijective _ tBij,Finset.image_union]
  have Cn : C₀.image T = A.C := by
    have v := normalized_major_recover (C₀.image T) (N₀.image T) A.H (T h) common missing
    rw [Nn] at v
    exact v
  have es := applyKeySign_involutive p
  have Xrest : (B.Zᶜ).image (mountRepeatAffine δ b) = X := by
    change ((A.Z.image (applyKeySign p))ᶜ).image (mountRepeatAffine δ b) = X
    rw [← image_compl_bijective _ ⟨es.injective,es.surjective⟩,← Zn]
    exact mount_restore X L.distinctY b p hb
  have Yrest : ({-1,1} : Finset K).image (mountRepeatAffine δ b) = Y := by
    rw [← keySign_ends p,← Yn]
    exact mount_restore Y L.distinctY b p hb
  have Crest : B.C.image (mountRepeatAffine c d) = C₀ := by
    rw [signedChart_C p p' A,← Cn]
    exact mount_restore C₀ L.distinctE d p' hd
  have Nrest : B.N.image (mountRepeatAffine c d) = N₀ := by
    rw [signedChart_N p p' A,← Nn]
    exact mount_restore N₀ L.distinctE d p' hd
  refine Finset.mem_image.mpr ⟨(B,α,β,δ,c,b,d),
    Finset.mem_product.mpr ⟨inB,Finset.mem_univ _⟩,?_⟩
  unfold mountOneRepeatChart
  dsimp only
  rw [Xrest,Yrest,Crest,Nrest,original_layers U α,original_layers V β]

/-- Exact original sets, including the repeated physical column h, are
recovered from the signed normalized data. The unnormalized row and
column parity tags are retained as separate mount parameters. -/
theorem NativeLabels.in_mounted_chart_image
    {U V : Shore} {α β : Fin 2} {h : K} (L : NativeLabels U V α β h)
    (q : C22ProjectiveRoot) (positive : (U,V) ∈ positiveSites q 8 8)
    (shared : keys V β ∩ keys V (opp β) = {h}) (major : (keys U α).card = 6)
    (disjointRows : Disjoint (keys U α) (keys U (opp α))) :
    (U,V) ∈ (normalizedOneRepeatAccepted.product
      (Finset.univ : Finset OneRepeatMountParameters)).image mountOneRepeatChart := by
  exact L.in_mounted_chart_image_of shared normalizedOneRepeatAccepted
    (L.w8_disjoint_native_accepted q positive shared major disjointRows)
    (fun r c _ accepted => normalizedAccepted_sign r c accepted)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat
