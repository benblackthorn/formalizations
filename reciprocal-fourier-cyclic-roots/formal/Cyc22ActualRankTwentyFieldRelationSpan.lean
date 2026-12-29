module

public import Cyc22ActualRankTwentyLocalInputTwoPlane
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Data.Finset.Sum
public import Mathlib.Algebra.BigOperators.Ring.Finset

public section

/-! The actual rank-twenty complex relation space on the selected labels has dimension two. The
normalized chart vectors show that its two Fourier pivot evaluations are surjective, hence
injective. Read back that exact two-coordinate reconstruction through the faithful matched field
embedding. This proves exhaustion of supported matched-field relations by the displayed input
chart, not exhaustion of any set of masks. No transformed plane or rank-twenty exclusion. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

attribute [local instance] c22MatchedCyclotomic11Field
attribute [local instance] c22MatchedCyclotomic11ResidueIdeal_isPrime

private def C22ComplexTagRelationOn (q : C22ProjectiveRoot) (E : Finset FourierTag22)
    (w : FourierTag22 → ℂ) : Prop :=
  (∀ k : FourierTag22, k ∉ E → w k = 0) ∧
    (∑ k : FourierTag22, w k • (c22PhysicalProjectiveDecone q).form k) = 0

private theorem c22_rankTwenty_complex_pivot_reconstruct (q : C22ProjectiveRoot)
    (E : Finset FourierTag22) (hLeft : E.toLeft.card = 11) (hRight : E.toRight.card = 11)
    (hRank : (c22PhysicalProjectiveDecone q).centralRank E = 20)
    (i j : ↥E) (u v w : FourierTag22 → ℂ)
    (hu : C22ComplexTagRelationOn q E u) (hv : C22ComplexTagRelationOn q E v)
    (hw : C22ComplexTagRelationOn q E w)
    (huI : u i.val = 1) (huJ : u j.val = 0) (hvI : v i.val = 0) (hvJ : v j.val = 1)
    (k : FourierTag22) :
    w k = w i.val * u k + w j.val * v k := by
  classical
  let D := c22PhysicalProjectiveDecone q
  let f : ↥E → C22ProjectiveForm := fun a => D.form a.val
  let L := Fintype.linearCombination ℂ f
  let Q := L.ker
  let : FiniteDimensional ℂ (↥E → ℂ) := Module.Finite.of_basis (Pi.basisFun ℂ ↥E)
  have hRange : Module.finrank ℂ L.range = D.centralRank E :=
    congrArg (fun S : Submodule ℂ C22ProjectiveForm => Module.finrank ℂ S)
      (Fintype.range_linearCombination ℂ f)
  have hDomain : Module.finrank ℂ (↥E → ℂ) = E.card :=
    (Module.finrank_pi ℂ).trans (Fintype.card_coe E)
  have hNull : D.centralRank E + Module.finrank ℂ ↥Q = E.card := by
    simpa only [Q, hRange, hDomain] using LinearMap.finrank_range_add_finrank_ker L
  have hCard : E.toLeft.card + E.toRight.card = E.card := Finset.card_toLeft_add_card_toRight
  have hR : D.centralRank E = 20 := hRank
  have hQ : Module.finrank ℂ ↥Q = 2 := by omega
  have hIn (d : FourierTag22 → ℂ) (hd : C22ComplexTagRelationOn q E d) :
      (fun a : ↥E => d a.val) ∈ Q := by
    apply LinearMap.mem_ker.mpr
    have hExtend : zeroExtend22 E (fun a : ↥E => d a.val) = d := by
      funext a
      by_cases ha : a ∈ E
      · simp only [zeroExtend22, dite_eq_left ha]
      · simp only [zeroExtend22, dite_eq_right ha, hd.1 a ha]
    have h := c22Actual_zeroExtend22_form_sum q E (fun a : ↥E => d a.val)
    rw [hExtend] at h
    exact h.symm.trans hd.2
  let U : ↥Q := ⟨fun a : ↥E => u a.val, hIn u hu⟩
  let V : ↥Q := ⟨fun a : ↥E => v a.val, hIn v hv⟩
  let W : ↥Q := ⟨fun a : ↥E => w a.val, hIn w hw⟩
  let T : ↥Q →ₗ[ℂ] (ℂ × ℂ) :=
    ((LinearMap.proj i : (↥E → ℂ) →ₗ[ℂ] ℂ).comp Q.subtype).prod
      ((LinearMap.proj j : (↥E → ℂ) →ₗ[ℂ] ℂ).comp Q.subtype)
  have hTC (a b : ℂ) : T (a • U + b • V) = (a,b) := by
    apply Prod.ext
    · change a * u i.val + b * v i.val = a
      rw [huI, hvI, mul_one, mul_zero, add_zero]
    · change a * u j.val + b * v j.val = b
      rw [huJ, hvJ, mul_zero, mul_one, zero_add]
  have hSurj : Function.Surjective T := by
    rintro ⟨a, b⟩
    exact ⟨a • U + b • V, hTC a b⟩
  have hDim : Module.finrank ℂ ↥Q = Module.finrank ℂ (ℂ × ℂ) := by
    simp only [hQ, Module.finrank_prod, CommSemiring.finrank_self]
  have hInj : Function.Injective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hDim).mpr hSurj
  have hW : W = w i.val • U + w j.val • V := by
    apply hInj
    exact (hTC (w i.val) (w j.val)).symm
  by_cases hk : k ∈ E
  · exact congrArg (fun z : ↥Q => z.val ⟨k,hk⟩) hW
  · simp only [hw.1 k hk, hu.1 k hk, hv.1 k hk, mul_zero, add_zero]

private theorem c22_matchedLocalTaggedCoefficient_map (q : C22ProjectiveRoot)
    (k : FourierTag22) (a : Fin 22) :
    c22MatchedCyclotomic11LocalToField q (c22MatchedLocalTaggedCoefficient q k a) =
      c22MatchedFieldTaggedCoefficient k a := by
  cases k with
  | inl j =>
      by_cases h : a = j
      · simp only [c22MatchedLocalTaggedCoefficient,
            c22MatchedFieldTaggedCoefficient, ite_eq_left h, map_one]
      · simp only [c22MatchedLocalTaggedCoefficient,
            c22MatchedFieldTaggedCoefficient, ite_eq_right h, map_zero]
  | inr j => exact c22MatchedLocalFourierEntry_map q j a

theorem c22MatchedLocalTaggedRelation_toField (q : C22ProjectiveRoot)
    (d : FourierTag22 → C22MatchedCyclotomic11AtResiduePrime q)
    (hd : C22MatchedLocalTaggedRelation q d) :
    C22MatchedFieldTaggedRelation (c22MatchedCyclotomic11LocalToField q ∘ d) := by
  intro a
  simpa only [Function.comp_apply, map_sum, map_mul, map_zero,
      c22_matchedLocalTaggedCoefficient_map] using
    congrArg (c22MatchedCyclotomic11LocalToField q) (hd a)

namespace C22ActualLocalInputTwoPlane

variable {q : C22ProjectiveRoot} {E : Finset FourierTag22}

theorem field_relation_reconstruct (P : C22ActualLocalInputTwoPlane q E)
    (hLeft : E.toLeft.card = 11) (hRight : E.toRight.card = 11)
    (hRank : (c22PhysicalProjectiveDecone q).centralRank E = 20)
    (w : FourierTag22 → C22MatchedCyclotomic11)
    (hw : C22MatchedFieldTaggedRelation w) (hOff : ∀ k : FourierTag22, k ∉ E → w k = 0)
    (k : FourierTag22) :
    w k = w (.inr P.pivotFirst) *
        c22MatchedCyclotomic11LocalToField q (c22MatchedLocalRelationOfInput q P.chart.first k) +
      w (.inr P.pivotSecond) *
        c22MatchedCyclotomic11LocalToField q
            (c22MatchedLocalRelationOfInput q P.chart.second k) := by
  let φ := c22MatchedCyclotomic11LocalToField q
  let e := c22MatchedCyclotomic11Embedding q
  let u (k : FourierTag22) := e (φ (c22MatchedLocalRelationOfInput q P.chart.first k))
  let v (k : FourierTag22) := e (φ (c22MatchedLocalRelationOfInput q P.chart.second k))
  let z (k : FourierTag22) := e (w k)
  have hu : C22ComplexTagRelationOn q E u := by
    refine ⟨?_, (c22MatchedFieldTaggedRelation_iff_actual_map q _).mp
      (c22MatchedLocalTaggedRelation_toField q _ P.actual_coordinate_equations.1)⟩
    intro l hl
    simp only [u, P.first_supported l hl, map_zero]
  have hv : C22ComplexTagRelationOn q E v := by
    refine ⟨?_, (c22MatchedFieldTaggedRelation_iff_actual_map q _).mp
      (c22MatchedLocalTaggedRelation_toField q _ P.actual_coordinate_equations.2)⟩
    intro l hl
    simp only [v, P.second_supported l hl, map_zero]
  have hz : C22ComplexTagRelationOn q E z := by
    refine ⟨?_, (c22MatchedFieldTaggedRelation_iff_actual_map q _).mp hw⟩
    intro l hl
    simp only [z, hOff l hl, map_zero]
  obtain ⟨hFi, hFj, hSi, hSj⟩ := P.chart.pivotValues φ
    (c22MatchedCyclotomic11LocalToField_injective q)
  have huI : u (Sum.inr P.pivotFirst) = 1 := by
    simp only [u, c22MatchedLocalRelationOfInput, hFi, map_one]
  have huJ : u (Sum.inr P.pivotSecond) = 0 := by
    simp only [u, c22MatchedLocalRelationOfInput, hFj, map_zero]
  have hvI : v (Sum.inr P.pivotFirst) = 0 := by
    simp only [v, c22MatchedLocalRelationOfInput, hSi, map_zero]
  have hvJ : v (Sum.inr P.pivotSecond) = 1 := by
    simp only [v, c22MatchedLocalRelationOfInput, hSj, map_one]
  have h :=
    c22_rankTwenty_complex_pivot_reconstruct q E hLeft hRight hRank
      ⟨Sum.inr P.pivotFirst, P.pivotFirst_mem⟩ ⟨Sum.inr P.pivotSecond, P.pivotSecond_mem⟩
      u v z hu hv hz huI huJ hvI hvJ k
  apply c22MatchedCyclotomic11Embedding_injective q
  simpa only [u, v, z, e, φ, map_add, map_mul] using h

/-- Exact equality on full original tags, not just inclusion of the
eleven Fourier input coordinates. -/
theorem field_tagged_span_iff (P : C22ActualLocalInputTwoPlane q E)
    (hLeft : E.toLeft.card = 11) (hRight : E.toRight.card = 11)
    (hRank : (c22PhysicalProjectiveDecone q).centralRank E = 20)
    (w : FourierTag22 → C22MatchedCyclotomic11) :
    (C22MatchedFieldTaggedRelation w ∧ ∀ k : FourierTag22, k ∉ E → w k = 0) ↔
      w ∈ c22LiteralMappedTwoColumnSpan (c22MatchedCyclotomic11LocalToField q)
        (c22MatchedLocalRelationOfInput q P.chart.first)
        (c22MatchedLocalRelationOfInput q P.chart.second) := by
  let φ := c22MatchedCyclotomic11LocalToField q
  let u := φ ∘ c22MatchedLocalRelationOfInput q P.chart.first
  let v := φ ∘ c22MatchedLocalRelationOfInput q P.chart.second
  change _ ↔ w ∈ Submodule.span C22MatchedCyclotomic11
    ({u, v} : Set (FourierTag22 → C22MatchedCyclotomic11))
  constructor
  · rintro ⟨hw, hOff⟩
    apply (Submodule.mem_span_pair (R := C22MatchedCyclotomic11)).mpr
    refine ⟨w (.inr P.pivotFirst), w (.inr P.pivotSecond), ?_⟩
    funext k
    exact (P.field_relation_reconstruct hLeft hRight hRank w hw hOff k).symm
  · intro hw
    obtain ⟨a, b, hab⟩ := (Submodule.mem_span_pair (R := C22MatchedCyclotomic11)).mp hw
    have hEq (k : FourierTag22) : w k = a * u k + b * v k := (congrFun hab k).symm
    have hu : C22MatchedFieldTaggedRelation u :=
      c22MatchedLocalTaggedRelation_toField q _ P.actual_coordinate_equations.1
    have hv : C22MatchedFieldTaggedRelation v :=
      c22MatchedLocalTaggedRelation_toField q _ P.actual_coordinate_equations.2
    constructor
    · intro t
      let M (k : FourierTag22) := c22MatchedFieldTaggedCoefficient k t
      change (∑ k : FourierTag22, M k * w k) = 0
      calc
        _ = a * (∑ k : FourierTag22, M k * u k) + b * (∑ k : FourierTag22, M k * v k) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl ?_
          intro k _
          rw [hEq k]
          ring
        _ = _ := by
          have hU : (∑ k : FourierTag22, M k * u k) = 0 := hu t
          have hV : (∑ k : FourierTag22, M k * v k) = 0 := hv t
          simp only [hU, hV, mul_zero, add_zero]
    · intro k hk
      simp only [hEq k, u, v, Function.comp_apply, P.first_supported k hk, P.second_supported k hk,
        map_zero, mul_zero, add_zero]

end C22ActualLocalInputTwoPlane

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
