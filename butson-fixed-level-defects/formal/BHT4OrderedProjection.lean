module

public import BHT4NoSmallComplement
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Exponential

public section

/- Select actual directions from their span. No additivity of the set
   of directions is used. Each insertion below multiplies on the left;
   the factors are not permuted. -/
namespace BHT4Block.Physical

open NormedSpace (exp exp_zero)
open scoped Matrix.Norms.Operator

/-- Real span of exponential directions of the subgroup. -/
@[expose] noncomputable def axes (H : Subgroup Full) : Submodule ℝ Space :=
  Submodule.span ℝ {X | direction H X}

theorem direction_basis (H : Subgroup Full) :
    ∃ (ι : Type) (_ : Fintype ι) (b : Module.Basis ι ℝ (axes H)),
      ∀ i, direction H (b i : Space) := by
  let : FiniteDimensional ℝ Space := FiniteDimensional.trans ℝ ℂ Space
  let T : Set (axes H) := {v | direction H (v : Space)}
  have hT : Submodule.span ℝ T = ⊤ :=
    Submodule.span_span_coe_preimage (R := ℝ) (s := {X : Space | direction H X})
  have independent : LinearIndepOn ℝ id (∅ : Set (axes H)) := linearIndepOn_empty ℝ id
  have inside : (∅ : Set (axes H)) ⊆ T := Set.empty_subset _
  let b := Module.Basis.extendLe independent inside hT.ge
  have selected : Set.range b ⊆ T :=
    Module.Basis.extendLe_subset independent inside hT.ge
  exact ⟨_,FiniteDimensional.fintypeBasisIndex b,b,
    fun i => selected (Set.mem_range_self i)⟩

theorem strict_exp_linear (A : Space →L[ℝ] Space) :
    HasStrictFDerivAt (fun x => exp (A x)) A 0 := by
  have at_zero : HasStrictFDerivAt exp (1 : Space →L[ℝ] Space) (A 0) := by
    rw [map_zero]
    exact hasStrictFDerivAt_exp_zero
  simpa only [ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp] using
    HasStrictFDerivAt.comp (0 : Space) at_zero A.hasStrictFDerivAt

theorem strict_mul_one {f g : Space → Space} {A B : Space →L[ℝ] Space}
    (hf : f 0 = 1) (hg : g 0 = 1)
    (df : HasStrictFDerivAt f A 0) (dg : HasStrictFDerivAt g B 0) :
    HasStrictFDerivAt (fun x => f x * g x) (A + B) 0 := by
  have d := df.mul' dg
  rw [hf, hg] at d
  have sum : (1 : Space) • B + MulOpposite.op (1 : Space) • A = A + B := by
    apply ContinuousLinearMap.ext
    intro v
    change (1 : Space) * B v + A v * 1 = A v + B v
    rw [one_mul, mul_one, add_comm]
  rw [← sum]
  exact d

private theorem ordered_terms {ι : Type} (H : Subgroup Full)
    (b : Module.Basis ι ℝ (axes H)) (hb : ∀ i, direction H (b i : Space))
    (w : ι → Space →L[ℝ] ℝ) (s : Finset ι) :
    ∃ (f : Space → Space) (A : Space →L[ℝ] Space),
      f 0 = 1 ∧ (∀ x, f x ∈ carrier H) ∧ HasStrictFDerivAt f A 0 ∧
      ∀ x, A x = ∑ i ∈ s, w i x • (b i : Space) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 1, 0, rfl, fun _ => ⟨1,H.one_mem,rfl⟩,
      hasStrictFDerivAt_const (1 : Space) (0 : Space), ?_⟩
    intro x
    rw [Finset.sum_empty]; rfl
  | @insert i s hi ih =>
    obtain ⟨f,A,hf,hit,df,hA⟩ := ih
    let B := (w i).smulRight (b i : Space)
    have start : exp (B 0) = 1 := by rw [map_zero, exp_zero]
    refine ⟨fun x => exp (B x) * f x, B + A, ?_, ?_,
      strict_mul_one (f := fun x => exp (B x)) start hf (strict_exp_linear B) df, ?_⟩
    · simp only [start, hf, one_mul]
    · exact fun x => mul_mem H _ (hb i (w i x)) _ (hit x)
    · intro x
      change B x + A x = _
      rw [Finset.sum_insert hi, hA x]; rfl

theorem ordered_projection (H : Subgroup Full) (M : Submodule ℝ Space)
    (split : IsCompl (axes H) M) :
    ∃ (f : Space → Space) (A : Space →L[ℝ] Space),
      f 0 = 1 ∧ (∀ x, f x ∈ carrier H) ∧ HasStrictFDerivAt f A 0 ∧
      ∀ x, A x = (axes H).projection M split x := by
  let : FiniteDimensional ℝ Space := FiniteDimensional.trans ℝ ℂ Space
  obtain ⟨ι,fi,b,hb⟩ := direction_basis H
  let : Fintype ι := fi
  let p := (axes H).projectionOnto M split
  let w (i : ι) : Space →L[ℝ] ℝ := LinearMap.toContinuousLinearMap ((b.coord i).comp p)
  obtain ⟨f,A,hf,hit,df,hA⟩ := ordered_terms H b hb w Finset.univ
  refine ⟨f,A,hf,hit,df,?_⟩
  intro x
  rw [hA x, ← Submodule.coe_projectionOnto_apply split x]
  have coord := congrArg (axes H).subtype (b.sum_repr (p x))
  rw [map_sum] at coord
  simp only [map_smul] at coord
  exact coord

end BHT4Block.Physical
