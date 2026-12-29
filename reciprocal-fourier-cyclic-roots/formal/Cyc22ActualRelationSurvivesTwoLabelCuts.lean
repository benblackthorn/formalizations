module

public import Cyc22PhysicalProjectiveDeconeAdapter
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.StdBasis

public section

/-! A nonzero actual C22 relation survives two prescribed label cuts when the original relation
space has dimension greater than two. The cut coefficients are zero on the original tagged
subtype, so this is only a support statement, not a new balanced, cyclic, or flat label set. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton

theorem c22Actual_exists_relation_zero_on_two_labels_of_rank_gap (q : C22ProjectiveRoot)
    (E : Finset FourierTag22) (i j : ↥E)
    (hGap : (c22PhysicalProjectiveDecone q).centralRank E + 2 < E.card) :
    ∃ c : ↥E → ℂ, c ≠ 0 ∧ c i = 0 ∧ c j = 0 ∧
      (∑ k : ↥E, c k • (c22PhysicalProjectiveDecone q).form k.val) = 0 := by
  let D := c22PhysicalProjectiveDecone q
  let v : ↥E → C22ProjectiveForm := fun k => D.form k.val
  let L := Fintype.linearCombination ℂ v
  let K := L.ker
  let : FiniteDimensional ℂ (↥E → ℂ) := Module.Finite.of_basis (Pi.basisFun ℂ ↥E)
  have hRank : Module.finrank ℂ L.range = D.centralRank E :=
    congrArg (fun S : Submodule ℂ C22ProjectiveForm => Module.finrank ℂ S)
      (Fintype.range_linearCombination ℂ v)
  have hDomain : Module.finrank ℂ (↥E → ℂ) = E.card :=
    (Module.finrank_pi ℂ).trans (Fintype.card_coe E)
  have hNull : D.centralRank E + Module.finrank ℂ K = E.card := by
    simpa only [K, hRank, hDomain] using LinearMap.finrank_range_add_finrank_ker L
  let cut : ↥K →ₗ[ℂ] (ℂ × ℂ) :=
    ((LinearMap.proj i : (↥E → ℂ) →ₗ[ℂ] ℂ).comp K.subtype).prod
      ((LinearMap.proj j : (↥E → ℂ) →ₗ[ℂ] ℂ).comp K.subtype)
  have hSmall : Module.finrank ℂ (ℂ × ℂ) < Module.finrank ℂ K := by
    have hStrict : D.centralRank E + 2 < E.card := hGap
    simp only [Module.finrank_prod, CommSemiring.finrank_self]
    omega
  obtain ⟨a, ha, hne⟩ := cut.ker.ne_bot_iff.mp
    (LinearMap.ker_ne_bot_of_finrank_lt (f := cut) hSmall)
  have hCuts : (a.val i, a.val j) = (0 : ℂ × ℂ) := LinearMap.mem_ker.mp ha
  have hNonzero : a.val ≠ 0 := fun h => hne (Subtype.ext h)
  have hRelation : L a.val = 0 := LinearMap.mem_ker.mp a.property
  exact ⟨a.val, hNonzero, congrArg Prod.fst hCuts, congrArg Prod.snd hCuts, hRelation⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
