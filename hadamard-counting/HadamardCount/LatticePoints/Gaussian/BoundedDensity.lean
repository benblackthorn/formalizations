/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Statements.LatticePoints
public import HadamardCount.LatticePoints.Gaussian.CharacterOrthonormality
import HadamardCount.LatticePoints.Gaussian.TypicalRadius
import HadamardCount.LatticePoints.Gaussian.LatticeCover
import HadamardCount.LatticePoints.Gaussian.PeriodSums

/-!
# A measure of bounded support from a covering bound

If every translate `x + L` meets the closed ball of radius `R` about the origin, a Gaussian
cut off outside that ball and divided by its periodization over `L` is the density of a
probability measure supported in the ball, whose image modulo `L` is invariant under
translation. The covering makes the periodization positive, and the full Gaussian sum
bounds it. For a lattice whose dual is weakly stable, `R = 16√n` serves, and the count of
`TypicalRadius` then bounds the number of frequencies with differences integral on `L`.
-/

public section

noncomputable section
open Set Module MeasureTheory MeasureTheory.Measure
open scoped ENNReal InnerProductSpace
namespace HadamardCount.LatticePoints
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n:ℕ}

/-- If every translate `x + L` of the lattice `L` of `b` meets the closed ball of radius
`R` about the origin, there is a probability measure supported in that ball whose image
modulo `L` is invariant under translation. -/
theorem exists_uniform_density_in_covering_ball (b:Basis (Fin n) ℝ E) (R:ℝ)
    (hcover : ∀x:E,∃z:E,z∈basisLattice b ∧ ‖z+x‖≤R) :
    ∃ μ:Measure E, IsProbabilityMeasure μ ∧
      (Measure.map ((↑):E→E⧸basisLattice b) μ).IsAddLeftInvariant ∧
        μ.real {x:E | R<‖x‖}=0 := by
  classical
  let K:=basisLattice b
  let S:Set E:={x|‖x‖≤R}
  let F:=ZSpan.fundamentalDomain b
  let ν:=b.addHaar
  let g := S.indicator (gaussianWeight (E:=E) 1)
  let w := fun y => g y / periodMass K g y
  let π : E→E⧸K := (↑)
  have : Countable K := Countable.of_equiv (Fin n→ℤ)
    (b.restrictScalars ℤ).equivFun.toEquiv.symm
  have : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  have hS : MeasurableSet S := measurableSet_le measurable_norm measurable_const
  have hg : Measurable g := by apply Measurable.indicator _ hS; unfold gaussianWeight; fun_prop
  have hw : Measurable w := hg.div (measurable_periodMass K hg)
  have hpos (y:E) : periodMass K g y≠0 := by
    obtain ⟨z,hz,hr⟩:=hcover y
    have hpoint : 0<g (z+y) := by
      rw [show g=S.indicator (gaussianWeight (E:=E) 1) from rfl,
        Set.indicator_of_mem (show z+y∈S from hr)]
      exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)
    exact (hpoint.trans_le (le_tsum (fun z : K => g ((z : E) + y)) ⟨z,hz⟩)).ne'
  have hfin (y:E) : periodMass K g y≠⊤ := by
    apply ne_top_of_le_ne_top _ (show periodMass K g y≤periodMass K (gaussianWeight 1) y from
      tsum_le_tsum (fun z => by
        by_cases h:((z:E)+y)∈S
        · simp [g,h]
        · simp [g,h]))
    rw [periodMass_basis_gaussian b 1 zero_lt_one]; exact ENNReal.ofReal_ne_top
  have hperiod (y:E) : (∑' k:K,w ((k:E)+y))=1 := normalized_periodizes_to_one K g hpos hfin y
  have hF : IsAddFundamentalDomain K F ν := ZSpan.isAddFundamentalDomain' b ν
  have hmF : MeasurableSet F := ZSpan.fundamentalDomain_measurableSet b
  have hπ : Measurable π := QuotientAddGroup.measurable_coe
  have eqm := quotient_map_of_constant_periodization K ν F hF w hw 1 hperiod
  have hmass := congrArg (fun μ:Measure (E⧸K)=>μ univ) eqm
  change Measure.map π (ν.withDensity w) univ =
    (1 • Measure.map π (ν.restrict F)) univ at hmass
  have hmass' : (ν.withDensity w) univ=ν F := by
    simpa only [one_smul,Measure.map_apply hπ MeasurableSet.univ,preimage_univ,
      restrict_apply_univ] using hmass
  have h0 : ν F≠0 := ZSpan.measure_fundamentalDomain_ne_zero b
  have hnot : ν F≠⊤ := ne_of_lt
    ((measure_mono (ZSpan.fundamentalDomain_subset_parallelepiped b)).trans_lt
    (show b.addHaar (_root_.parallelepiped b)<⊤ by rw [b.addHaar_self]; exact ENNReal.one_lt_top))
  refine ⟨(ν F)⁻¹ • ν.withDensity w,⟨?_⟩,?_,?_⟩
  · rw [smul_apply,hmass']; exact ENNReal.inv_mul_cancel h0 hnot
  · rw [Measure.map_smul _ hπ.aemeasurable]
    have hi := uniform_quotient_of_constant_periodization K ν F hF hmF w hw 1 hperiod
    constructor
    intro q
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective q
    have ht : Measurable (fun z : E ⧸ K => (↑y : E ⧸ K) + z) :=
      QuotientAddGroup.measurable_from_quotient.mpr (hπ.comp (measurable_const_add y))
    rw [Measure.map_smul _ ht.aemeasurable, hi.map_add_left_eq_self]
  · have hscomp : {x:E|R<‖x‖}=Sᶜ := by ext x; simp [S]
    rw [hscomp,measureReal_def,smul_apply,withDensity_apply w hS.compl]
    have hzero : ∫⁻ y in Sᶜ, w y ∂ν = 0 := (setLIntegral_eq_zero_iff hS.compl hw).mpr
      (ae_of_all _ (fun x hx => by simp [w,g,Set.indicator_of_notMem hx]))
    simp [hzero]

/-- For a lattice of full rank in `E` whose dual is weakly stable, such a measure exists
with `R = 16√(dim E)`. -/
theorem dualWeaklyStable_uniform_bounded_density [FiniteDimensional ℝ E] (b:Basis (Fin n) ℝ E)
    (hweak:DualWeaklyStable (Submodule.span ℤ (Set.range b))) :
    ∃ μ:Measure E,IsProbabilityMeasure μ ∧
      (Measure.map ((↑):E→E⧸basisLattice b) μ).IsAddLeftInvariant ∧
      μ.real {x:E | 16*Real.sqrt (finrank ℝ E)<‖x‖}=0 := by
  apply exists_uniform_density_in_covering_ball
  intro x
  obtain ⟨z,hz,h⟩ := dualWeaklyStable_cover_sq _ hweak x
  refine ⟨z,hz,?_⟩
  have hsq := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) (finrank ℝ E))
  nlinarith [norm_nonneg (z+x),Real.sqrt_nonneg (finrank ℝ E),
    sq_nonneg (16*Real.sqrt (finrank ℝ E)-‖z+x‖)]

/-- Let the lattice `L` of a basis `b` of `E` have weakly stable dual. Distinct frequencies
of norm at most `r` whose differences have integer inner products with `L` number at most
`2 binom(n + d, d)`, where `n = dim E` and `d = 1 + ⌈64πr√n/log 2⌉`. -/
theorem translate_count_dualWeaklyStable_euclidean {ι:Type*} [Fintype ι] [FiniteDimensional ℝ E]
    (b:Basis (Fin n) ℝ E) (hweak:DualWeaklyStable (Submodule.span ℤ (Set.range b)))
    (r:ℝ) (hr0:0≤r) (ξ:ι→E) (hξ:Function.Injective ξ)
    (hint:∀i j,IntegralOnSubgroup (basisLattice b) (ξ j-ξ i)) (hr:∀i,‖ξ i‖≤r) :
    let d:=⌈2*(2*Real.pi*r*(16*Real.sqrt (finrank ℝ E)))/Real.log 2⌉₊+1
    Fintype.card ι≤2*Nat.choose (finrank ℝ E+d) d := by
  obtain ⟨μ,hp,hu,ht⟩ := dualWeaklyStable_uniform_bounded_density b hweak
  have : IsProbabilityMeasure μ := hp
  exact translate_count_from_uniform_truncated_density (basisLattice b) μ hu r _ hr0 (by positivity)
    (ht.trans_le (by norm_num)) ξ hξ hint hr

end HadamardCount.LatticePoints
