module

import Cyc22L198MaskLine
public import Cyc22SupportAxes
public import Cyc22ActualCanonicalBalancedCircuitFamily
import Cyc22FlatExactRelation
import Cyc22ActualTaggedDenseProperOfCircuit
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

open RF.CyclicRootRoles.At22.Literal renaming reflected_size → right_size

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
namespace C22Incidence.SupportReadback

open Legendre.Kary.Signed.Laurent.FourierNewton
open Cyc22.LengthInterface (G coeff wave subFourier freqZeros ExactSupport Lines)
open Cyc22.LengthInterface.Erasure.Moving
  (fwd reflected wave_inverse wave_reverse wave_read)
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags
  (K readWave dim read_rank twice)

open RF.FlatExact (incidentSpan form_mem exists_exact_zero_of_rank_gain
  exists_exact_relation_of_connected)

noncomputable section

private theorem gain (q : C22ProjectiveRoot) (S : Finset FourierTag22)
    (x : C22ProjectivePoint)
    (z : ∀ m, (c22PhysicalProjectiveDecone q).form m x = 0 ↔ m ∈ S) :
    IsLabelRankFlat (c22PhysicalProjectiveDecone q).centralRank S := by
  intro i outside
  let L := (c22PhysicalProjectiveDecone q).form
  have killed : incidentSpan L S ≤ LinearMap.ker (Module.Dual.eval ℂ C22ProjectivePoint x) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact (z _).mpr j.property
  change Module.finrank ℂ (incidentSpan L S) < Module.finrank ℂ (incidentSpan L (insert i S))
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_of_ne ?_ ?_
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact form_mem L (Finset.mem_insert_of_mem j.property)
  · intro eq
    have h : L i ∈ incidentSpan L S := by
      rw [eq]
      exact form_mem L (Finset.mem_insert_self i S)
    exact outside ((z i).mp (killed h))

private theorem restrict_relation (q : C22ProjectiveRoot) (S : Finset FourierTag22)
    (a : FourierTag22 → ℂ)
    (rel : (∑ m, a m • (c22PhysicalProjectiveDecone q).form m) = 0)
    (s : ∀ m, a m ≠ 0 ↔ m ∈ S) :
    (∑ m : ↥S, a m.val • (c22PhysicalProjectiveDecone q).form m.val) = 0 := by
  let f : FourierTag22 → C22ProjectiveForm := fun m => a m • (c22PhysicalProjectiveDecone q).form m
  calc
    _ = ∑ m ∈ S, f m := Finset.sum_attach S f
    _ = ∑ m, f m := by
      apply Finset.sum_subset (Finset.subset_univ S)
      intro m _ hm
      have h : a m = 0 := not_not.mp (fun ne => hm ((s m).mp ne))
      change a m • (c22PhysicalProjectiveDecone q).form m = 0
      rw [h,zero_smul]
    _ = 0 := rel

private theorem balance (q : C22ProjectiveRoot) (A V : Finset G)
    (ca : A.card = 11) (cv : V.card = 11) :
    (∑ m ∈ marks A V, (c22PhysicalProjectiveDecone q).weight m) = 0 := by
  have sz := right_size V
  have cj : (freqZeros V).card = 11 := by omega
  erw [marks,Finset.sum_disjSum]
  change (∑ _i ∈ A, (-1 : ℂ)) + (∑ _j ∈ freqZeros V, (1 : ℂ)) = 0
  rw [Finset.sum_const,Finset.sum_const,ca,cj,smul_neg,neg_add_cancel]

/-- Both exact axes on a single mask suffice. Neither an erased
rank table nor witnesses chosen on different masks suffice. -/
theorem dense_of_live (q : C22ProjectiveRoot) (A V : Finset G)
    (h : Cyc22.LengthInterface.Live q.val A V) :
    marks A V ∈ c22ActualCanonicalDenseBalancedLabels q := by
  unfold Cyc22.LengthInterface.Live Lines at h
  obtain ⟨ca,cv,r,u,w,su,sw,fu,fw⟩ := h
  have sz := right_size V
  have count : (marks A V).card = 22 := by
    erw [marks,Finset.card_disjSum]
    change A.card + (freqZeros V).card = 22
    omega
  have rank := (rank_readback q A V cv).mpr r
  have z := (zero_axis q A V w).mpr ⟨sw,fw⟩
  obtain ⟨a,rel,s⟩ := (relation_axis q A V).mpr ⟨u,su,fu⟩
  apply (mem_c22ActualCanonicalDenseBalancedLabels q _).mpr
  refine ⟨?_,balance q A V ca cv⟩
  exact c22CentralRank_denseProper_of_rank21_le_of_full_support_relation q _ count
    (le_of_eq rank.symm) (fun m => a m.val) (fun m => (s _).mpr m.property)
    (restrict_relation q _ a rel s) (gain q _ _ z)

/-- The return direction uses the actual canonical circuit theorem
for both eleven-element shores and rank 21. Connectedness and flatness
produce the two exact vectors over the same complex field. -/
theorem live_of_dense (q : C22ProjectiveRoot) (A V : Finset G)
    (h : marks A V ∈ c22ActualCanonicalDenseBalancedLabels q) :
    Cyc22.LengthInterface.Live q.val A V := by
  obtain ⟨ca,cj,r,_,_⟩ := c22ActualCanonicalDenseBalancedLabels_circuit q _ h
  erw [marks,Finset.toLeft_disjSum] at ca
  erw [marks,Finset.toRight_disjSum] at cj
  change A.card = 11 at ca
  change (freqZeros V).card = 11 at cj
  have sz := right_size V
  have cv : V.card = 11 := by omega
  have two : 2 ≤ (marks A V).card := by
    erw [marks,Finset.card_disjSum]
    change 2 ≤ A.card + (freqZeros V).card
    omega
  have outside : ∃ m, m ∉ marks A V := by
    by_contra none
    have allA : A = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro i
      by_contra hi
      exact none ⟨.inl i,fun hmem => hi (Finset.inl_mem_disjSum.mp hmem)⟩
    rw [allA,Finset.card_univ,ZMod.card] at ca
    omega
  have d := ((mem_c22ActualCanonicalDenseBalancedLabels q _).mp h).1
  let L := (c22PhysicalProjectiveDecone q).form
  obtain ⟨x,_,z⟩ := exists_exact_zero_of_rank_gain L (marks A V) d.flat outside
  obtain ⟨u,su,fu⟩ := (relation_axis q A V).mp
    (exists_exact_relation_of_connected L (marks A V) two d.indecomposable)
  have w := (zero_axis q A V (reflected q.val x)).mp (by
    erw [wave_inverse q.property]
    exact z)
  exact ⟨ca,cv,(rank_readback q A V cv).mp r,u,reflected q.val x,su,w.1,fu,w.2⟩

end

end C22Incidence.SupportReadback
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
