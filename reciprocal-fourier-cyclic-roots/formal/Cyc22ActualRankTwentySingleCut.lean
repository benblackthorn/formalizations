module

public import Cyc22ActualTwoCutRelationZeroExtension
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Data.Finset.Sum

public section

/-! At actual C22 selected rank twenty and widths 11+11, a single specified coefficient cut
still has a nonzero supported relation. This is a one-evaluation kernel in a two-dimensional
relation space, not a claim that two independent cuts have a common nonzero solution. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

theorem c22Actual_rankTwenty_exists_relation_zero_at_one_selected_tag
    (q : C22ProjectiveRoot) (E : Finset FourierTag22)
    (hLeft : E.toLeft.card = 11) (hRight : E.toRight.card = 11)
    (hRank : (c22PhysicalProjectiveDecone q).centralRank E = 20) (k : ↥E) :
    ∃ d : FourierTag22 → ℂ, d ≠ 0 ∧
      (∑ i : FourierTag22, d i • (c22PhysicalProjectiveDecone q).form i) = 0 ∧
      (∀ i, d i ≠ 0 → i ∈ E) ∧ d k.val = 0 := by
  classical
  let D := c22PhysicalProjectiveDecone q
  let f : ↥E → C22ProjectiveForm := fun i => D.form i.val
  let L := Fintype.linearCombination ℂ f
  let P := L.ker
  let : FiniteDimensional ℂ (↥E → ℂ) := Module.Finite.of_basis (Pi.basisFun ℂ ↥E)
  have hRange : Module.finrank ℂ L.range = D.centralRank E :=
    congrArg (fun Q : Submodule ℂ C22ProjectiveForm => Module.finrank ℂ Q)
      (Fintype.range_linearCombination ℂ f)
  have hDomain : Module.finrank ℂ (↥E → ℂ) = E.card :=
    (Module.finrank_pi ℂ).trans (Fintype.card_coe E)
  have hNull : D.centralRank E + Module.finrank ℂ ↥P = E.card := by
    simpa only [P, hRange, hDomain] using LinearMap.finrank_range_add_finrank_ker L
  have hE : E.toLeft.card + E.toRight.card = E.card := Finset.card_toLeft_add_card_toRight
  have hR : D.centralRank E = 20 := hRank
  have hP : Module.finrank ℂ ↥P = 2 := by omega
  let cut : ↥P →ₗ[ℂ] ℂ := (LinearMap.proj k : (↥E → ℂ) →ₗ[ℂ] ℂ).comp P.subtype
  have hLt : Module.finrank ℂ ℂ < Module.finrank ℂ ↥P := by
    rw [CommSemiring.finrank_self, hP]; decide
  obtain ⟨u, hu, huNe⟩ := cut.ker.ne_bot_iff.mp
    (LinearMap.ker_ne_bot_of_finrank_lt (f := cut) hLt)
  let d := zeroExtend22 E u.val
  have huVal : u.val ≠ 0 := fun h => huNe (Subtype.ext h)
  have hd : d ≠ 0 := c22Actual_zeroExtend22_ne_zero E u.val huVal
  have hRel : (∑ i : FourierTag22, d i • D.form i) = 0 :=
    (c22Actual_zeroExtend22_form_sum q E u.val).trans (LinearMap.mem_ker.mp u.property)
  have hCut : u.val k = 0 := LinearMap.mem_ker.mp hu
  exact ⟨d, hd, hRel, c22Actual_zeroExtend22_support_subset E u.val,
    (c22Actual_zeroExtend22_apply_selected E u.val k).trans hCut⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
