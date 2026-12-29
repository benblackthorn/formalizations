module

public import Order25GapPairAction
public import Order25GapPairSamples
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Order25GapPairIntertwine

public section

/- Explicit coordinate comparison. No entry of the diagonal similarity
   or its inverse is assumed, and the angular matrix has 625 indices. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Spectral

/-- The 625 pairs of row and column labels used as spectral coordinates. -/
abbrev Grid := LegendrePairs.Order25.FifthCensus.GapPair.Sampling.Cell
/-- Complex vectors indexed by all entries of a matrix of order 25. -/
abbrev Vector := Grid → ℂ
/-- Complex linear operators on the 625 entry coordinates. -/
abbrev Endo := Vector →ₗ[ℂ] Vector
/-- Matrices for linear maps on the complex space of the 625 entry coordinates. -/
abbrev Mat := Matrix Grid Grid ℂ

/-- The linear action of the matrix on complex column vectors. -/
@[expose]
def action (M : Mat) : Endo where
  toFun x i := ∑ j, M i j * x j
  map_add' x y := by
    funext i
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c x := by
    funext i
    change (∑ j, M i j * (c * x j)) = c * ∑ j, M i j * x j
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => ?_
    ring

/-- The coordinate vector supported at j with value one there. -/
def e (j : Grid) : Vector := fun i => if i=j then 1 else 0

theorem expand (x : Vector) : (∑ j, x j • e j) = x := by
  funext i
  rw [Finset.sum_apply,Finset.sum_eq_single i]
  · simp [e]
  · intro j _ n
    simp [e,Ne.symm n]
  · simp

theorem entry (M : Mat) (i j : Grid) : action M (e j) i = M i j := by
  change (∑ k, M i k * e j k) = _
  rw [Finset.sum_eq_single j]
  · simp [e]
  · intro k _ ne
    simp [e,ne]
  · simp

/-- Read the matrix of an operator by applying it to each coordinate vector. -/
def coeff (U : Endo) : Mat := Matrix.of fun i j => U (e j) i

theorem apply_coeff (U : Endo) (x : Vector) (i : Grid) :
    (∑ k, coeff U i k * x k) = U x i := by
  calc
    _ = U (∑ k, x k • e k) i := by
      rw [map_sum,Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul]
      change U (e k) i * x k = x k * U (e k) i
      exact mul_comm _ _
    _ = _ := by rw [expand]

theorem composite (U T : Endo) (i j : Grid) :
    (coeff U * coeff T) i j = U (T (e j)) i := by
  rw [Matrix.mul_apply]
  exact apply_coeff U (T (e j)) i

theorem transfer (M N : Mat) (U : Vector ≃ₗ[ℂ] Vector)
    (h : ∀ x, U (action M x) = action N (U x)) : M.charpoly = N.charpoly := by
  let Q := (action M).comp U.symm.toLinearMap
  have left : coeff Q * coeff U.toLinearMap = M := by
    apply Matrix.ext
    intro i j
    rw [composite]
    change action M (U.symm (U (e j))) i = _
    rw [U.symm_apply_apply,entry]
  have right : coeff U.toLinearMap * coeff Q = N := by
    apply Matrix.ext
    intro i j
    rw [composite]
    change U (action M (U.symm (e j))) i = _
    rw [h,U.apply_symm_apply,entry]
  exact (congrArg Matrix.charpoly left.symm).trans
    ((Matrix.charpoly_mul_comm _ _).trans (congrArg Matrix.charpoly right))

/-- Identify entry-indexed vectors with matrices of velocities. -/
@[expose]
def unroll : Vector ≃ₗ[ℂ] V where
  toFun x := Matrix.of fun i j => x (i,j)
  invFun X t := X t.1 t.2
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The rectangle matrix for either exceptional-profile example at exponent multiplier u. -/
@[expose]
def kernel (b : Bool) (u : F) : Mat :=
  Matrix.of fun x y => rectangle (board b u) x.1 x.2 y.1 y.2

theorem applied (b : Bool) (u : F) (x : Vector) :
    unroll (action (kernel b u) x) = actOn (board b u) (unroll x) := by
  apply Matrix.ext
  intro i j
  change (∑ y : Grid, kernel b u (i,j) y * x y) = _
  rw [Fintype.sum_prod_type]; rfl

/-- Transfer the mode rephasing to entry-indexed vectors to compare characteristic polynomials. -/
def changeBasis (u : F) : Vector ≃ₗ[ℂ] Vector :=
  unroll.trans ((Gauge.fullShift u).trans unroll.symm)

theorem matched (u : F) (hu : u ≠ 0) :
    (kernel true u).charpoly = (kernel false u).charpoly := by
  apply transfer _ _ (changeBasis u)
  intro x
  apply unroll.injective
  have eq (v : Vector) : unroll (changeBasis u v) = Gauge.fullShift u (unroll v) :=
    unroll.apply_symm_apply _
  rw [eq,applied,Gauge.actual u hu,applied,eq]

end LegendrePairs.Order25.FifthCensus.GapPair.Spectral
end
