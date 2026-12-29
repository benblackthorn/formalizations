module

public import Order25GapPairPhysicalTickets
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! Write the physical equations as a matrix kernel and deduce equal rational and complex
nullities from equality of ranks. -/

public section

namespace LegendrePairs.Order25.FifthCensus.GapPair

/-- An ordered row pair and one of the four comparisons against residue four. -/
abbrev CoeffRow := Axis × Axis × Fin 4
/-- A position in the velocity matrix before the Fourier change. -/
abbrev VelocitySlot := LegendrePairs.Order25.FifthCensus.GapData.Grid

variable {K L : Type} [Field K] [Field L]

/-- The indicator that column j has exponent difference t between rows i and l. -/
@[expose] def bucketWeight (K : Type) [Field K] (A : GapData.EMatrix)
    (i l : Axis) (t : F) (j : Axis) : K :=
  if A i j - A l j = t then 1 else 0

/-- Row (i,l,m) represents literal bucket m minus literal bucket 4.
Column (x,j) is the original velocity slot V x j. -/
@[expose] def physicalCoeffMatrix (K : Type) [Field K] (A : GapData.EMatrix) :
    Matrix CoeffRow VelocitySlot K :=
  Matrix.of fun (i,l,m) (x,j) =>
    (bucketWeight K A i l (m.val : F) j - bucketWeight K A i l 4 j) *
      ((if x = i then 1 else 0) - (if x = l then 1 else 0))

theorem physicalCoeffMatrix_map (σ : K →+* L) (A : GapData.EMatrix) :
    (physicalCoeffMatrix K A).map σ = physicalCoeffMatrix L A := by
  ext ⟨i,l,m⟩ ⟨x,j⟩
  change σ ((bucketWeight K A i l (m.val : F) j - bucketWeight K A i l 4 j) *
      ((if x = i then 1 else 0) - (if x = l then 1 else 0))) =
    (bucketWeight L A i l (m.val : F) j - bucketWeight L A i l 4 j) *
      ((if x = i then 1 else 0) - (if x = l then 1 else 0))
  simp only [bucketWeight, map_mul, map_sub]
  split_ifs <;> simp

theorem physicalCoeffMatrix_read (A : GapData.EMatrix)
    (V : GapData.Motion K) (i l : Axis) (m : Fin 4) :
    (physicalCoeffMatrix K A).mulVec (fun j => V j.1 j.2) (i,l,m) =
      physicalBucket A V i l (m.val : F) - physicalBucket A V i l 4 := by
  classical
  unfold Matrix.mulVec dotProduct
  rw [Fintype.sum_prod_type_right]
  unfold physicalBucket
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (∑ x : Axis,
    (bucketWeight K A i l (m.val : F) j - bucketWeight K A i l 4 j) *
      ((if x = i then 1 else 0) - (if x = l then 1 else 0)) * V x j) = _
  set a := bucketWeight K A i l (m.val : F) j - bucketWeight K A i l 4 j
  have factor (x : Axis) :
      a * ((if x = i then 1 else 0) - (if x = l then 1 else 0)) * V x j =
      a * ((if x = i then V x j else 0) - (if x = l then V x j else 0)) := by
    split_ifs <;> simp
  have pick (p : Axis) : (∑ x : Axis, if x = p then V x j else 0) = V p j := by
    rw [Finset.sum_eq_single p]
    · exact ite_eq_left rfl
    · intro x _ hx
      exact ite_eq_right hx
    · simp
  simp only [factor]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  simp only [pick]
  unfold a bucketWeight
  split_ifs <;> simp

theorem physicalCoeffMatrix_ker_iff (A : GapData.EMatrix)
    (v : VelocitySlot → K) :
    v ∈ (physicalCoeffMatrix K A).mulVecLin.ker ↔
      ∀ i l, four (physicalBucket A (fun x y => v (x,y)) i l) = (0,0,0,0) := by
  let V : GapData.Motion K := fun x y => v (x,y)
  have read (i l : Axis) (m : Fin 4) :
      (physicalCoeffMatrix K A).mulVecLin v (i,l,m) =
        physicalBucket A V i l (m.val : F) - physicalBucket A V i l 4 :=
    physicalCoeffMatrix_read A V i l m
  rw [LinearMap.mem_ker]
  constructor
  · intro e i l
    have atRow (m : Fin 4) :
        physicalBucket A V i l (m.val : F) - physicalBucket A V i l 4 = 0 :=
      (read i l m).symm.trans (congrFun e (i,l,m))
    change (physicalBucket A V i l 0 - physicalBucket A V i l 4,
      physicalBucket A V i l 1 - physicalBucket A V i l 4,
      physicalBucket A V i l 2 - physicalBucket A V i l 4,
      physicalBucket A V i l 3 - physicalBucket A V i l 4) = (0,0,0,0)
    have h0 : physicalBucket A V i l 0 - physicalBucket A V i l 4 = 0 := atRow 0
    have h1 : physicalBucket A V i l 1 - physicalBucket A V i l 4 = 0 := atRow 1
    have h2 : physicalBucket A V i l 2 - physicalBucket A V i l 4 = 0 := atRow 2
    have h3 : physicalBucket A V i l 3 - physicalBucket A V i l 4 = 0 := atRow 3
    rw [h0, h1, h2, h3]
  · intro e
    funext r
    rcases r with ⟨i,l,m⟩
    rw [read]
    have h := e i l
    have split : ∀ m : Fin 4, m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by decide
    rcases split m with rfl | rfl | rfl | rfl
    · exact congrArg Prod.fst h
    · exact congrArg (fun t => t.2.1) h
    · exact congrArg (fun t => t.2.2.1) h
    · exact congrArg (fun t => t.2.2.2) h

/-- Both kernels have the same nullity once rank of this exact matrix is
transported along the rational embedding. This lemma takes only that
precise remaining rank equality, not any velocity-space equality. -/
theorem physicalCoeffMatrix_nullity_of_rank (A : GapData.EMatrix)
    (h : (physicalCoeffMatrix ℚ A).rank = (physicalCoeffMatrix ℂ A).rank) :
    Module.finrank ℚ ↥((physicalCoeffMatrix ℚ A).mulVecLin.ker) =
      Module.finrank ℂ ↥((physicalCoeffMatrix ℂ A).mulVecLin.ker) := by
  have hQ := (physicalCoeffMatrix ℚ A).mulVecLin.finrank_range_add_finrank_ker
  have hC := (physicalCoeffMatrix ℂ A).mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin, Module.finrank_pi, h] at hQ
  rw [Matrix.finrank_range_mulVecLin, Module.finrank_pi] at hC
  exact Nat.add_left_cancel (hQ.trans hC.symm)

end LegendrePairs.Order25.FifthCensus.GapPair
