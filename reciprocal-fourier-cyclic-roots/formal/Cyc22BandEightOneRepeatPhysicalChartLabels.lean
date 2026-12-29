module

public import Cyc22BandEightOneRepeatNormalizedUniverse

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat

open scoped BigOperators
open AdjFold.Twelve (opp)
open ZeroRepeat (omittedCols)

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- Exact supplied endpoint order; the first lands at −1 and the second
at +1. Row and column have separate affine centers and scales. -/
@[expose] def oneRepeatEndpointNormalize (l r u : K) : K :=
  (u-(l+r)/2)/((r-l)/2)

theorem oneRepeatEndpointNormalize_inj {l r : K} (lr : l ≠ r) :
    Function.Injective (oneRepeatEndpointNormalize l r) := by
  have nz : (r-l)/2 ≠ 0 := div_ne_zero (sub_ne_zero.mpr (Ne.symm lr)) (by decide)
  intro x y eq
  unfold oneRepeatEndpointNormalize at eq
  have same := congrArg (fun z : K => z*((r-l)/2)) eq
  simp only [div_mul_cancel₀ _ nz] at same
  exact sub_left_inj.mp same

theorem oneRepeatEndpointNormalize_ends {l r : K} (lr : l ≠ r) :
    oneRepeatEndpointNormalize l r l = -1 ∧ oneRepeatEndpointNormalize l r r = 1 := by
  have nz : (r-l)/2 ≠ 0 := div_ne_zero (sub_ne_zero.mpr (Ne.symm lr)) (by decide)
  constructor <;> unfold oneRepeatEndpointNormalize <;> apply (div_eq_iff nz).mpr <;>
    field_simp [(by decide : (2 : K) ≠ 0)] <;> ring

theorem row_centered_from_mean {X : Finset K} {l r : K}
    (lr : l ≠ r) (major : X.card = 6) (mean : (∑ u ∈ X,u)/6 = (l+r)/2) :
    (∑ u ∈ ((Xᶜ).image (oneRepeatEndpointNormalize l r)),u) = 0 := by
  classical
  have hinj := oneRepeatEndpointNormalize_inj lr
  rw [Finset.sum_image hinj.injOn]
  have universal : (∑ u : K,u) = 0 := by decide
  have zsum : (∑ u ∈ Xᶜ,u) = -(∑ u ∈ X,u) := by
    apply eq_neg_iff_add_eq_zero.mpr
    rw [Finset.sum_compl_add_sum]
    exact universal
  have zcard : (Xᶜ).card = 5 := by rw [Finset.card_compl,major]; decide
  have sum_eq : (∑ u ∈ Xᶜ,u) = 5*((l+r)/2) := by
    have h₆ : (6 : K) ≠ 0 := by decide
    have e := (div_eq_iff h₆).mp mean
    rw [zsum,e]
    calc
      -(((l+r)/2)*6) = ((l+r)/2)*(-6) := by ring
      _ = 5*((l+r)/2) := by rw [show (-6 : K) = 5 by decide,mul_comm]
  simp only [oneRepeatEndpointNormalize,div_eq_mul_inv,← Finset.sum_mul,
    Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,zcard,sum_eq]
  ring

/-- Actual normalized chart selection from the shared literal carrier.
This proves the finite universe contains the physical chart. It does not
assert the affine Fourier matrix identity or any modular determinant. -/
theorem NativeLabels.normalized_one_repeat_mem
    {U V : Shore} {α β : Fin 2} {h : K} (L : NativeLabels U V α β h)
    (q : C22ProjectiveRoot) (positive : (U,V) ∈ positiveSites q 8 8)
    (shared : keys V β ∩ keys V (opp β) = {h})
    (major : (keys U α).card = 6)
    (disjointRows : Disjoint (keys U α) (keys U (opp α))) :
    let R := oneRepeatEndpointNormalize (L.y 0).val (L.y 1).val
    let T := oneRepeatEndpointNormalize (L.e 0).val (L.e 1).val
    (⟨((keys U α)ᶜ).image R,T h,
      (omittedCols (keys V β) (keys V (opp β))).image T⟩ :
      OneRepeatNormalizedChart) ∈ oneRepeatNormalizedCharts := by
  classical
  let R := oneRepeatEndpointNormalize (L.y 0).val (L.y 1).val
  let T := oneRepeatEndpointNormalize (L.e 0).val (L.e 1).val
  have r := oneRepeatEndpointNormalize_inj L.distinctY
  have t := oneRepeatEndpointNormalize_inj L.distinctE
  have re := oneRepeatEndpointNormalize_ends L.distinctY
  have te := oneRepeatEndpointNormalize_ends L.distinctE
  have mean := oneRepeat_mean_of_W_main_low_zeros
    (fun i => (L.z i).val) (fun i => (L.a i).val)
    (L.y 0).val (L.y 1).val h (L.e 0).val (L.e 1).val (∑ x ∈ keys U α,x)
    (Subtype.val_injective.comp L.z.injective) (Subtype.val_injective.comp L.a.injective)
    (fun i => L.avoid i 0) (fun i => L.avoid i 1) L.distinctY
    (L.notShared 0) (L.notShared 1) L.distinctE L.complementSum
    ⟨L.positive_W_low q positive shared (d := 11) (by decide),
     L.positive_W_low q positive shared (d := 12) (by decide)⟩
  have notX (j : Fin 2) : (L.y j).val ∈ (keys U α)ᶜ := by
    apply Finset.mem_compl.mpr
    exact fun hc => Finset.disjoint_left.mp disjointRows hc (L.y j).property
  have eZ : normalizedEndpoints ⊆ ((keys U α)ᶜ).image R := by
    intro x hx
    rcases Finset.mem_insert.mp hx with e | e
    · exact Finset.mem_image.mpr ⟨(L.y 0).val,notX 0,re.1.trans e.symm⟩
    · have eq := Finset.mem_singleton.mp e
      exact Finset.mem_image.mpr ⟨(L.y 1).val,notX 1,re.2.trans eq.symm⟩
  have notE : T h ∉ normalizedEndpoints := by
    intro hm
    rcases Finset.mem_insert.mp hm with eq | eq
    · exact L.notShared 0 (t (te.1.trans eq.symm))
    · exact L.notShared 1 (t (te.2.trans (Finset.mem_singleton.mp eq).symm))
  refine normalized_chart_mem _ _ (T h) ?_ eZ
    (row_centered_from_mean L.distinctY major mean) notE ?_ ?_
  · rw [Finset.card_image_of_injective _ (show Function.Injective R from r),
      Finset.card_compl,major]
    decide
  · rw [Finset.card_image_of_injective _ t,← Fintype.card_coe,
      ← Fintype.card_congr L.a]
    decide
  · apply Finset.disjoint_left.mpr
    intro u hu hn
    obtain ⟨x,hx,eq⟩ := Finset.mem_image.mp hu
    have clear : x ∉ keys V (opp β) := by
      have hc : x ∈ (keys V β ∪ keys V (opp β))ᶜ := hx
      exact fun hh => Finset.mem_compl.mp hc (Finset.mem_union_right _ hh)
    have rep : h ∈ keys V (opp β) :=
      (Finset.mem_inter.mp (show h ∈ keys V β ∩ keys V (opp β) by rw [shared]; simp)).2
    have inN (j : Fin 2) : (L.e j).val ∈ keys V (opp β) :=
      Finset.mem_of_mem_erase (L.e j).property
    rcases Finset.mem_insert.mp hn with e | e
    · exact clear ((t (eq.trans e)).symm ▸ rep)
    · rcases Finset.mem_insert.mp e with near | near
      · exact clear ((t (eq.trans (near.trans te.1.symm))).symm ▸ inN 0)
      · have last := Finset.mem_singleton.mp near
        exact clear ((t (eq.trans (last.trans te.2.symm))).symm ▸ inN 1)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat
