module

public import Cyc22ActualRankTwentyFixedFullSupportOutputMember
public import Cyc22LiteralPiPerturbationExactSupport
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

public section

/-! Every nonzero reduced word of the independently normalized output plane has a full-support
lift. The perturbation scalar is local; the finitely many zero tests are on all original tagged
field coefficients. Only output integrality is asserted, and the field inverse uses the same
reciprocal root. There is no identification with the input residue lattice. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

attribute [local instance] c22MatchedCyclotomic11Field
attribute [local instance] c22MatchedCyclotomic11CharZero
attribute [local instance] c22MatchedCyclotomic11ResidueIdeal_isPrime

private theorem c22_exists_mapped_piPerturbation_exact_support {A K ι : Type*}
    [CommRing A] [Infinite A] [Field K] (φ : A →+* K) (hφ : Function.Injective φ)
    (π : A) (hπ : φ π ≠ 0) (E : Finset ι) (base full : ι → K)
    (hOff : ∀ i : ι, i ∉ E → base i = 0)
    (hFull : ∀ i : ι, full i ≠ 0 ↔ i ∈ E) :
    ∃ scale : A, ∀ i : ι, c22PiPerturbation (φ π) (φ scale) base full i ≠ 0 ↔ i ∈ E := by
  classical
  let bad (i : ↥E) : Set A := {scale | c22PiPerturbation (φ π) (φ scale) base full i.val = 0}
  have hFinite (i : ↥E) : (bad i).Finite := by
    apply Set.Subsingleton.finite
    intro a ha b hb
    have hEq : c22PiPerturbation (φ π) (φ a) base full i.val =
        c22PiPerturbation (φ π) (φ b) base full i.val := ha.trans hb.symm
    change base i.val + (φ π * φ a) * full i.val =
      base i.val + (φ π * φ b) * full i.val at hEq
    exact hφ (mul_left_cancel₀ hπ
      (mul_right_cancel₀ ((hFull i.val).2 i.property) (add_left_cancel hEq)))
  let U := ⋃ i : ↥E, bad i
  have hU : U.Finite := Set.finite_iUnion hFinite
  obtain ⟨scale, hScale⟩ := hU.exists_notMem
  refine ⟨scale, fun i => ⟨?_,?_⟩⟩
  · intro h
    by_contra hOut
    have hZ : full i = 0 := by
      by_contra hf
      exact hOut ((hFull i).1 hf)
    exact h (by simp only [c22PiPerturbation, hOff i hOut, hZ, mul_zero, add_zero])
  · intro hi hZ
    exact hScale (Set.mem_iUnion.mpr ⟨⟨i,hi⟩,hZ⟩)

namespace C22ActualLocalOutputTwoPlane

variable {q : C22ProjectiveRoot} {E : Finset FourierTag22} {P : C22ActualLocalInputTwoPlane q E}

/-- An affine coordinate perturbation continues as the identical
linear combination of full field relations on all original tags. -/
theorem fieldTaggedLift_add_scaled (C : C22ActualLocalOutputTwoPlane P)
    (hLeft : E.toLeft.card = 11) (hRight : E.toRight.card = 11)
    (hRank : (c22PhysicalProjectiveDecone q).centralRank E = 20)
    (a b c d t : C22MatchedCyclotomic11AtResiduePrime q) :
    C.fieldTaggedLift (a + t*c) (b + t*d) = fun k =>
      C.fieldTaggedLift a b k +
          c22MatchedCyclotomic11LocalToField q t * C.fieldTaggedLift c d k := by
  let φ := c22MatchedCyclotomic11LocalToField q
  let u := C.fieldTaggedLift a b
  let v := C.fieldTaggedLift c d
  have hu := (C.fieldTaggedLift_relation_support hLeft hRight hRank a b).1
  have hv := (C.fieldTaggedLift_relation_support hLeft hRight hRank c d).1
  have hSum : C22MatchedFieldTaggedRelation (fun k => u k + φ t * v k) := by
    intro p
    let M (k : FourierTag22) := c22MatchedFieldTaggedCoefficient k p
    change (∑ k : FourierTag22, M k * (u k + φ t * v k)) = 0
    calc
      _ = (∑ k : FourierTag22, M k * u k) + φ t * (∑ k : FourierTag22, M k * v k) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl ?_
        intro k _
        ring
      _ = _ := by
        have hu' : (∑ k : FourierTag22, M k * u k) = 0 := hu p
        have hv' : (∑ k : FourierTag22, M k * v k) = 0 := hv p
        simp only [hu', hv', mul_zero, add_zero]
  apply c22MatchedFieldTaggedRelation_coordinate_injective q
    (C.fieldTaggedLift_relation_support hLeft hRight hRank (a + t*c) (b + t*d)).1 hSum
  intro k
  change φ ((a + t*c) * C.chart.first k + (b + t*d) * C.chart.second k) =
    φ (a * C.chart.first k + b * C.chart.second k) +
      φ t * φ (c * C.chart.first k + d * C.chart.second k)
  simp only [map_add,map_mul]
  ring

/-- A primitive original output residue is retained exactly on its
literal coordinate sites; its lift is a full-support field relation
on both original shores. -/
theorem exists_fullSupport_lift_of_nonzero_reduced_output (C : C22ActualLocalOutputTwoPlane P)
    (hCyc : C22ActualProperBalancedCyclicFlat q E)
    (hLeft : E.toLeft.card = 11) (hRight : E.toRight.card = 11)
    (hRank : (c22PhysicalProjectiveDecone q).centralRank E = 20)
    (w : Fin 22 → ZMod 11)
    (hw : w ∈ Submodule.span (ZMod 11) ({C.firstReduced,C.secondReduced} : Set (Fin 22 → ZMod 11)))
    (hwLive : w ≠ 0) :
    ∃ a b : C22MatchedCyclotomic11AtResiduePrime q,
      (∀ k : FourierTag22, C.fieldTaggedLift a b k ≠ 0 ↔ k ∈ E) ∧
      C22MatchedFieldTaggedRelation (C.fieldTaggedLift a b) ∧
      (∀ k : Fin 22, c22MatchedCyclotomic11LocalResidueMap q (C.liftOutput a b k) = w k) ∧
      (c22MatchedCyclotomic11LocalResidueMap q ∘ C.liftOutput a b) ≠ 0 := by
  let φ := c22MatchedCyclotomic11LocalToField q
  have hφ : Function.Injective φ := c22MatchedCyclotomic11LocalToField_injective q
  let ρ := c22MatchedCyclotomic11LocalResidueMap q
  let π := c22MatchedCyclotomic11ToLocalRing q (c22MatchedCyclotomic11RootSubOne q)
  have hπ : φ π ≠ 0 := by
    intro h
    have hZ : algebraMap C22MatchedCyclotomic11Integers C22MatchedCyclotomic11
        (c22MatchedCyclotomic11RootSubOne q) = 0 := by
      simpa only [φ,π,c22MatchedCyclotomic11LocalToField_algebraMap] using h
    exact c22MatchedCyclotomic11RootSubOne_ne_zero q
      ((NumberField.RingOfIntegers.coe_eq_zero_iff (K := C22MatchedCyclotomic11)).mp hZ)
  have hρπ : ρ π = 0 := by
    change c22MatchedCyclotomic11LocalResidueMap q
      (algebraMap C22MatchedCyclotomic11Integers (C22MatchedCyclotomic11AtResiduePrime q)
        (c22MatchedCyclotomic11RootSubOne q)) = 0
    rw [c22MatchedCyclotomic11LocalResidueMap_algebraMap, c22MatchedCyclotomic11RootSubOne,
      map_sub, c22MatchedCyclotomic11ResidueMap_generator, map_one, sub_self]
  let : Infinite (C22MatchedCyclotomic11AtResiduePrime q) :=
    Infinite.of_injective (fun n : ℕ => (n : C22MatchedCyclotomic11AtResiduePrime q)) (by
      intro n m h
      apply (Nat.cast_injective (R := C22MatchedCyclotomic11))
      simpa only [map_natCast] using congrArg φ h)
  obtain ⟨r,s,hRS⟩ := (Submodule.mem_span_pair (R := ZMod 11)).mp hw
  let a₀ : C22MatchedCyclotomic11AtResiduePrime q := r.val
  let b₀ : C22MatchedCyclotomic11AtResiduePrime q := s.val
  have ha₀ : ρ a₀ = r := by simpa only [a₀,map_natCast] using ZMod.natCast_zmod_val r
  have hb₀ : ρ b₀ = s := by simpa only [b₀,map_natCast] using ZMod.natCast_zmod_val s
  obtain ⟨c,d,hFull⟩ := C.exists_fixed_fullSupport_output_member hCyc hLeft hRight hRank
  obtain ⟨scale,hExact⟩ := c22_exists_mapped_piPerturbation_exact_support φ hφ π hπ E
    (C.fieldTaggedLift a₀ b₀) (C.fieldTaggedLift c d)
    (C.fieldTaggedLift_relation_support hLeft hRight hRank a₀ b₀).2 hFull
  let a := a₀ + (π*scale)*c
  let b := b₀ + (π*scale)*d
  have hA : ρ a = r := by simp only [a,map_add,map_mul,hρπ,zero_mul,add_zero,ha₀]
  have hB : ρ b = s := by simp only [b,map_add,map_mul,hρπ,zero_mul,add_zero,hb₀]
  have hOutput (k : Fin 22) : ρ (C.liftOutput a b k) = w k := by
    change ρ (a * C.chart.first k + b * C.chart.second k) = w k
    rw [map_add,map_mul,map_mul,hA,hB]
    exact congrFun hRS k
  refine ⟨a,b,?_,(C.fieldTaggedLift_relation_support hLeft hRight hRank a b).1,hOutput,?_⟩
  · intro k
    have hExpand : C.fieldTaggedLift a b k =
        c22PiPerturbation (φ π) (φ scale) (C.fieldTaggedLift a₀ b₀) (C.fieldTaggedLift c d) k := by
      have h := congrFun (C.fieldTaggedLift_add_scaled hLeft hRight hRank a₀ b₀ c d (π*scale)) k
      simpa only [c22PiPerturbation,map_mul] using h
    rw [hExpand]
    exact hExact k
  · intro h
    apply hwLive
    funext k
    exact (hOutput k).symm.trans (congrFun h k)

end C22ActualLocalOutputTwoPlane

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
