module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Fintype.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Prove the rank formula for a sequence of checked Schur pivots. -/

public section
noncomputable section
namespace Order25.RowIncidence.Schur

open Module
variable {K : Type} [Field K] {m n : Type} [Fintype m] [Fintype n]

/-- Subtract z times the outer product of column c and row r, using z as the inverse pivot. -/
@[expose] def cut (A : Matrix m n K) (r : m) (c : n) (z : K) : Matrix m n K :=
  Matrix.of fun i j => A i j - (A r j*z)*A i c

private abbrev cols (A : Matrix m n K) := Submodule.span K (Set.range A.col)

private def clear (A : Matrix m n K) (r : m) (c : n) (z : K) :
    (m → K) →ₗ[K] (m → K) where
  toFun x i := x i - (x r*z)*A i c
  map_add' x y := by
    funext i
    change (x i+y i)-((x r+y r)*z)*A i c =
      (x i-(x r*z)*A i c)+(y i-(y r*z)*A i c)
    ring
  map_smul' a x := by
    funext i
    change a*x i-((a*x r)*z)*A i c = a*(x i-(x r*z)*A i c)
    ring

omit [Fintype m] [Fintype n] in
private theorem col_mem (A : Matrix m n K) (j : n) : A.col j ∈ cols A :=
  Submodule.subset_span ⟨j,rfl⟩

omit [Fintype m] [Fintype n] in
private theorem clear_mem (A : Matrix m n K) (r : m) (c : n) (z : K)
    (x : cols A) : clear A r c z x.val ∈ cols (cut A r c z) := by
  have h : (cols A).map (clear A r c z) ≤ cols (cut A r c z) := by
    change (Submodule.span K (Set.range A.col)).map _ ≤ _
    rw [Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro y ⟨v,⟨j,rfl⟩,rfl⟩
    exact col_mem (cut A r c z) j
  exact h ⟨x.val,x.property,rfl⟩

omit [Fintype m] [Fintype n] in
private theorem cut_sub (A : Matrix m n K) (r : m) (c : n) (z : K) :
    cols (cut A r c z) ≤ cols A := by
  apply Submodule.span_le.mpr
  rintro y ⟨j,rfl⟩
  change A.col j - (A r j*z) • A.col c ∈ cols A
  exact (cols A).sub_mem (col_mem A j) ((cols A).smul_mem _ (col_mem A c))

private def atRow (r : m) : (m → K) →ₗ[K] K where
  toFun x := x r
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype m] [Fintype n] in
private theorem row_zero (A : Matrix m n K) (r : m) (c : n) (z : K)
    (h : A r c*z=1) (y : cols (cut A r c z)) : y.val r=0 := by
  have hz : cols (cut A r c z) ≤ LinearMap.ker (atRow r) := by
    apply Submodule.span_le.mpr
    rintro v ⟨j,rfl⟩
    change A r j-(A r j*z)*A r c=0
    have hp : z*A r c=1 := (mul_comm _ _).trans h
    rw [mul_assoc,hp,mul_one,sub_self]
  exact hz y.property

private def frame (A : Matrix m n K) (r : m) (c : n) (z : K)
    (h : A r c*z=1) : cols A ≃ₗ[K] K × cols (cut A r c z) where
  toFun x := (x.val r, ⟨clear A r c z x.val,clear_mem A r c z x⟩)
  invFun x := ⟨(x.1*z) • A.col c+x.2.val,
    (cols A).add_mem ((cols A).smul_mem _ (col_mem A c)) (cut_sub A r c z x.2.property)⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    change (x.val r*z)*A i c+(x.val i-(x.val r*z)*A i c)=x.val i
    ring
  right_inv x := by
    have ha : (x.1*z)*A r c+x.2.val r=x.1 := by
      have hp : z*A r c=1 := (mul_comm _ _).trans h
      rw [row_zero A r c z h x.2,mul_assoc,hp,mul_one,add_zero]
    apply Prod.ext ha
    apply Subtype.ext
    funext i
    change (x.1*z)*A i c+x.2.val i-
      (((x.1*z)*A r c+x.2.val r)*z)*A i c=x.2.val i
    rw [ha]
    ring
  map_add' x y := by
    refine Prod.ext rfl ?_
    apply Subtype.ext
    exact map_add (clear A r c z) x.val y.val
  map_smul' t x := by
    refine Prod.ext rfl ?_
    apply Subtype.ext
    exact map_smul (clear A r c z) t x.val

omit [Fintype n] in
theorem rank_cut (A : Matrix m n K) (r : m) (c : n) (z : K)
    (h : A r c*z=1) : A.rank=1+(cut A r c z).rank := by
  have hr := (frame A r c z h).finrank_eq
  rw [finrank_prod,CommSemiring.finrank_self] at hr
  simpa only [Matrix.finrank_span_range_col] using hr

/-- The input after each pivot is a separate literal table. The verifier does
not recursively expand a chain of nested matrix expressions. -/
abbrev Stage (K m n : Type) := m × n × K × Matrix m n K

/-- Each pivot and inverse give the prescribed residual, ending at the zero matrix. -/
@[expose] def Checked (A : Matrix m n K) : List (Stage K m n) → Prop
  | [] => ∀ i j, A i j=0
  | (r,c,z,B)::tail =>
      A r c*z=1 ∧ (∀ i j, B i j = cut A r c z i j) ∧ Checked B tail

omit [Fintype n] in
theorem rank_of_checked (A : Matrix m n K) (ps : List (Stage K m n))
    (h : Checked A ps) : A.rank=ps.length := by
  induction ps generalizing A with
  | nil =>
      have e : A=0 := Matrix.ext h
      rw [e,Matrix.rank_zero]; rfl
  | cons p ps ih =>
      rcases p with ⟨r,c,z,B⟩
      change A r c*z=1 ∧ (∀ i j, B i j=cut A r c z i j) ∧ Checked B ps at h
      have e : B=cut A r c z := Matrix.ext h.2.1
      rw [rank_cut A r c z h.1,← e,ih B h.2.2]; simp [Nat.add_comm]

end Order25.RowIncidence.Schur
end
