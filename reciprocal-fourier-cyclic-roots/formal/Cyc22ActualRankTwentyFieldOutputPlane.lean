module

public import Cyc22ActualMatchedFieldOutputInverse
public import Cyc22ActualRankTwentyFieldRelationSpan
public import Mathlib.Algebra.GroupWithZero.Units.Basic

public section

/-! The exact two-dimensional field image on the original coordinate labels, with no scaling of
the input lattice. The two projected directions are independent because an actual relation is
recovered from these same literal output values by the reciprocal-root inverse. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

attribute [local instance] c22MatchedCyclotomic11Field

/-- Tagged cyclotomic coefficients reconstructed from a coordinate word. -/
@[expose] def c22MatchedFieldTaggedFromCoordinate (w : Fin 22 → C22MatchedCyclotomic11) :
    FourierTag22 → C22MatchedCyclotomic11
  | .inl a => w a
  | .inr j => c22MatchedFieldInputFromCoordinate w j

theorem c22MatchedFieldTaggedFromCoordinate_recovers (q : C22ProjectiveRoot)
    (d : FourierTag22 → C22MatchedCyclotomic11) (hd : C22MatchedFieldTaggedRelation d) :
    c22MatchedFieldTaggedFromCoordinate (fun a => d (.inl a)) = d := by
  funext k
  cases k with
  | inl a => rfl
  | inr j => exact c22MatchedFieldInputFromCoordinate_recovers q d hd j

namespace C22ActualLocalInputTwoPlane

variable {q : C22ProjectiveRoot} {E : Finset FourierTag22}

/-- Field image of the first localized input relation. -/
@[expose] def firstFieldOutput (P : C22ActualLocalInputTwoPlane q E) (a : Fin 22) :
    C22MatchedCyclotomic11 :=
  c22MatchedCyclotomic11LocalToField q (c22MatchedLocalRelationOfInput q P.chart.first (.inl a))

/-- Field image of the second localized input relation. -/
@[expose] def secondFieldOutput (P : C22ActualLocalInputTwoPlane q E) (a : Fin 22) :
    C22MatchedCyclotomic11 :=
  c22MatchedCyclotomic11LocalToField q (c22MatchedLocalRelationOfInput q P.chart.second (.inl a))

/-- Span of the two output vectors over the cyclotomic field. -/
abbrev fieldOutputSpan (P : C22ActualLocalInputTwoPlane q E) :
    Submodule C22MatchedCyclotomic11 (Fin 22 → C22MatchedCyclotomic11) :=
  Submodule.span C22MatchedCyclotomic11
    ({P.firstFieldOutput, P.secondFieldOutput} : Set (Fin 22 → C22MatchedCyclotomic11))

/-- This image is exactly the output word space of the actual selected
field relations, read back by the same-root inverse. -/
theorem fieldOutputSpan_iff (P : C22ActualLocalInputTwoPlane q E)
    (hLeft : E.toLeft.card = 11) (hRight : E.toRight.card = 11)
    (hRank : (c22PhysicalProjectiveDecone q).centralRank E = 20)
    (w : Fin 22 → C22MatchedCyclotomic11) :
    w ∈ P.fieldOutputSpan ↔
      C22MatchedFieldTaggedRelation (c22MatchedFieldTaggedFromCoordinate w) ∧
      ∀ k : FourierTag22, k ∉ E → c22MatchedFieldTaggedFromCoordinate w k = 0 := by
  constructor
  · intro hw
    obtain ⟨a, b, hEq⟩ := (Submodule.mem_span_pair (R := C22MatchedCyclotomic11)).mp hw
    let φ := c22MatchedCyclotomic11LocalToField q
    let u := φ ∘ c22MatchedLocalRelationOfInput q P.chart.first
    let v := φ ∘ c22MatchedLocalRelationOfInput q P.chart.second
    let d : FourierTag22 → C22MatchedCyclotomic11 := a • u + b • v
    have hd := (P.field_tagged_span_iff hLeft hRight hRank d).mpr
      ((Submodule.mem_span_pair (R := C22MatchedCyclotomic11)).mpr ⟨a,b,rfl⟩)
    have hInput : (fun j : Fin 22 => d (.inl j)) = w := by
      funext j
      exact congrFun hEq j
    rw [← hInput, c22MatchedFieldTaggedFromCoordinate_recovers q d hd.1]
    exact hd
  · rintro ⟨hw, hOff⟩
    apply (Submodule.mem_span_pair (R := C22MatchedCyclotomic11)).mpr
    let d := c22MatchedFieldTaggedFromCoordinate w
    refine ⟨d (.inr P.pivotFirst), d (.inr P.pivotSecond), ?_⟩
    funext j
    exact (P.field_relation_reconstruct hLeft hRight hRank d hw hOff (.inl j)).symm

theorem fieldOutputDirections_independent (P : C22ActualLocalInputTwoPlane q E)
    (hLeft : E.toLeft.card = 11) (hRight : E.toRight.card = 11)
    (hRank : (c22PhysicalProjectiveDecone q).centralRank E = 20)
    (a b : C22MatchedCyclotomic11)
    (h : ∀ j : Fin 22, a * P.firstFieldOutput j + b * P.secondFieldOutput j = 0) :
    a = 0 ∧ b = 0 := by
  let φ := c22MatchedCyclotomic11LocalToField q
  let u := φ ∘ c22MatchedLocalRelationOfInput q P.chart.first
  let v := φ ∘ c22MatchedLocalRelationOfInput q P.chart.second
  let d : FourierTag22 → C22MatchedCyclotomic11 := a • u + b • v
  have hd := (P.field_tagged_span_iff hLeft hRight hRank d).mpr
    ((Submodule.mem_span_pair (R := C22MatchedCyclotomic11)).mpr ⟨a,b,rfl⟩)
  have hZero : C22MatchedFieldTaggedRelation (0 : FourierTag22 → C22MatchedCyclotomic11) := by
    intro k
    simp
  have hD : d = 0 := c22MatchedFieldTaggedRelation_coordinate_injective q hd.1 hZero h
  obtain ⟨hFi, hFj, hSi, hSj⟩ := P.chart.pivotValues φ
    (c22MatchedCyclotomic11LocalToField_injective q)
  have hA := congrFun hD (Sum.inr P.pivotFirst)
  have hB := congrFun hD (Sum.inr P.pivotSecond)
  change a * φ (P.chart.first P.pivotFirst) + b * φ (P.chart.second P.pivotFirst) = 0 at hA
  change a * φ (P.chart.first P.pivotSecond) + b * φ (P.chart.second P.pivotSecond) = 0 at hB
  exact ⟨by simpa only [hFi, hSi, map_one, map_zero, mul_one, mul_zero, add_zero] using hA,
    by simpa only [hFj, hSj, map_one, map_zero, mul_one, mul_zero, zero_add] using hB⟩

/-- A literal nonzero output minor, before clearing denominators or
choosing the output chart's separately minimizing pivot. -/
theorem exists_fieldOutput_nonzero_minor (P : C22ActualLocalInputTwoPlane q E)
    (hLeft : E.toLeft.card = 11) (hRight : E.toRight.card = 11)
    (hRank : (c22PhysicalProjectiveDecone q).centralRank E = 20) :
    ∃ i j : Fin 22, c22LiteralTwoColumnMinor P.firstFieldOutput P.secondFieldOutput i j ≠ 0 := by
  classical
  let x := P.firstFieldOutput
  let y := P.secondFieldOutput
  have hX : ∃ i : Fin 22, x i ≠ 0 := by
    by_contra hn
    have hZero (i : Fin 22) : x i = 0 := by
      by_contra hi
      exact hn ⟨i,hi⟩
    have h := P.fieldOutputDirections_independent hLeft hRight hRank 1 0
      (fun i => by simpa only [one_mul, zero_mul, add_zero] using hZero i)
    exact one_ne_zero h.1
  obtain ⟨i, hi⟩ := hX
  by_contra h
  have hLinear (j : Fin 22) : -(y i / x i) * x j + (1 : C22MatchedCyclotomic11) * y j = 0 := by
    have hMinor : c22LiteralTwoColumnMinor x y i j = 0 := by
      by_contra hMinor
      exact h ⟨i,j,hMinor⟩
    have hMul : x i * y j = y i * x j := sub_eq_zero.mp hMinor
    have hY : y j = (y i * x j) / x i :=
      (eq_div_iff_mul_eq hi).2 ((mul_comm (y j) (x i)).trans hMul)
    rw [hY]
    simp only [div_eq_mul_inv]
    ring
  exact one_ne_zero
    (P.fieldOutputDirections_independent hLeft hRight hRank (-(y i / x i)) 1 hLinear).2

end C22ActualLocalInputTwoPlane

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
