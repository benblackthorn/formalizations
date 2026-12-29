module

public import Cyc22RankTwentyW1MomentQuarticIdentity
public import Mathlib.Data.Fin.VecNotation

public section

/-! Exact scalar root table for the rank-twenty, one-overlap quartic. The table counts only keys
outside {0,1}. It checks the eleven field parameters of the L42 polynomial, not any arrangement
masks, archive data, or the distinct quartic in the cap-ten proof. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- Division-free scalar evaluation, using 2⁻¹=6, 6⁻¹=2 and 24⁻¹=6 in F11. -/
def c22RankTwentyW1MomentQuarticValue (m r : ZMod 11) : ZMod 11 :=
  r^4-m*r^3+6*(m*(m-1))*r^2-2*(m*(m-1)*(m-2))*r+6*(m*(m-1)*(m-2)*(m-3))

theorem c22RankTwentyW1MomentQuartic_eval (m r : ZMod 11) :
    (c22RankTwentyW1MomentQuartic m).eval r = c22RankTwentyW1MomentQuarticValue m r := by
  have hInv (x y : ZMod 11) (hx : x ≠ 0) (hxy : x*y = 1) : x⁻¹ = y :=
    mul_left_cancel₀ hx ((mul_inv_cancel₀ hx).trans hxy.symm)
  have h2 : (2 : ZMod 11)⁻¹ = 6 := hInv 2 6 (by decide) (by decide)
  have h6 : (6 : ZMod 11)⁻¹ = 2 := hInv 6 2 (by decide) (by decide)
  have h24 : (24 : ZMod 11)⁻¹ = 6 := hInv 24 6 (by decide) (by decide)
  simp only [c22RankTwentyW1MomentQuartic,c22RankTwentyW1MomentQuarticValue,
    Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_C,Polynomial.eval_X,div_eq_mul_inv,h2,h6,h24]
  ring

/-- Roots of the normalized moment quartic outside zero and one. -/
def c22RankTwentyW1NormalizedQuarticRoots (m : ZMod 11) : Finset (ZMod 11) :=
  Finset.univ.filter (fun r => r ≠ 0 ∧ r ≠ 1 ∧ c22RankTwentyW1MomentQuarticValue m r = 0)

/-- Table of normalized quartic root counts indexed by the moment parameter. -/
def c22RankTwentyW1NormalizedQuarticRootCounts : Fin 11 → ℕ :=
  ![0,0,0,0,0,4,1,2,2,1,4]

private theorem normalized_keys_0 :
    c22RankTwentyW1NormalizedQuarticRoots 0 = ∅ := by
  apply Finset.ext
  intro x
  obtain ⟨j,rfl⟩ := (ZMod.finEquiv 11).surjective x
  simp only [c22RankTwentyW1NormalizedQuarticRoots,Finset.mem_filter,Finset.mem_univ,true_and]
  fin_cases j <;> decide

private theorem normalized_keys_1 :
    c22RankTwentyW1NormalizedQuarticRoots 1 = ∅ := by
  apply Finset.ext
  intro x
  obtain ⟨j,rfl⟩ := (ZMod.finEquiv 11).surjective x
  simp only [c22RankTwentyW1NormalizedQuarticRoots,Finset.mem_filter,Finset.mem_univ,true_and]
  fin_cases j <;> decide

private theorem normalized_keys_2 :
    c22RankTwentyW1NormalizedQuarticRoots 2 = ∅ := by
  apply Finset.ext
  intro x
  obtain ⟨j,rfl⟩ := (ZMod.finEquiv 11).surjective x
  simp only [c22RankTwentyW1NormalizedQuarticRoots,Finset.mem_filter,Finset.mem_univ,true_and]
  fin_cases j <;> decide

private theorem normalized_keys_3 :
    c22RankTwentyW1NormalizedQuarticRoots 3 = ∅ := by
  apply Finset.ext
  intro x
  obtain ⟨j,rfl⟩ := (ZMod.finEquiv 11).surjective x
  simp only [c22RankTwentyW1NormalizedQuarticRoots,Finset.mem_filter,Finset.mem_univ,true_and]
  fin_cases j <;> decide

private theorem normalized_keys_4 :
    c22RankTwentyW1NormalizedQuarticRoots 4 = ∅ := by
  apply Finset.ext
  intro x
  obtain ⟨j,rfl⟩ := (ZMod.finEquiv 11).surjective x
  simp only [c22RankTwentyW1NormalizedQuarticRoots,Finset.mem_filter,Finset.mem_univ,true_and]
  fin_cases j <;> decide

theorem normalized_keys_5 :
    c22RankTwentyW1NormalizedQuarticRoots 5 = {3,7,8,9} := by
  apply Finset.ext
  intro x
  obtain ⟨j,rfl⟩ := (ZMod.finEquiv 11).surjective x
  simp only [c22RankTwentyW1NormalizedQuarticRoots,Finset.mem_filter,Finset.mem_univ,true_and]
  fin_cases j <;> decide

private theorem normalized_keys_6 :
    c22RankTwentyW1NormalizedQuarticRoots 6 = {5} := by
  apply Finset.ext
  intro x
  obtain ⟨j,rfl⟩ := (ZMod.finEquiv 11).surjective x
  simp only [c22RankTwentyW1NormalizedQuarticRoots,Finset.mem_filter,Finset.mem_univ,true_and]
  fin_cases j <;> decide

private theorem normalized_keys_7 :
    c22RankTwentyW1NormalizedQuarticRoots 7 = {3,10} := by
  apply Finset.ext
  intro x
  obtain ⟨j,rfl⟩ := (ZMod.finEquiv 11).surjective x
  simp only [c22RankTwentyW1NormalizedQuarticRoots,Finset.mem_filter,Finset.mem_univ,true_and]
  fin_cases j <;> decide

private theorem normalized_keys_8 :
    c22RankTwentyW1NormalizedQuarticRoots 8 = {2,9} := by
  apply Finset.ext
  intro x
  obtain ⟨j,rfl⟩ := (ZMod.finEquiv 11).surjective x
  simp only [c22RankTwentyW1NormalizedQuarticRoots,Finset.mem_filter,Finset.mem_univ,true_and]
  fin_cases j <;> decide

private theorem normalized_keys_9 :
    c22RankTwentyW1NormalizedQuarticRoots 9 = {7} := by
  apply Finset.ext
  intro x
  obtain ⟨j,rfl⟩ := (ZMod.finEquiv 11).surjective x
  simp only [c22RankTwentyW1NormalizedQuarticRoots,Finset.mem_filter,Finset.mem_univ,true_and]
  fin_cases j <;> decide

theorem normalized_keys_10 :
    c22RankTwentyW1NormalizedQuarticRoots 10 = {3,4,5,9} := by
  apply Finset.ext
  intro x
  obtain ⟨j,rfl⟩ := (ZMod.finEquiv 11).surjective x
  simp only [c22RankTwentyW1NormalizedQuarticRoots,Finset.mem_filter,Finset.mem_univ,true_and]
  fin_cases j <;> decide

theorem c22RankTwentyW1_normalized_quartic_root_table (i : Fin 11) :
    (c22RankTwentyW1NormalizedQuarticRoots ((ZMod.finEquiv 11) i)).card =
      c22RankTwentyW1NormalizedQuarticRootCounts i := by
  fin_cases i
  · exact (congrArg Finset.card normalized_keys_0).trans (by decide)
  · exact (congrArg Finset.card normalized_keys_1).trans (by decide)
  · exact (congrArg Finset.card normalized_keys_2).trans (by decide)
  · exact (congrArg Finset.card normalized_keys_3).trans (by decide)
  · exact (congrArg Finset.card normalized_keys_4).trans (by decide)
  · exact (congrArg Finset.card normalized_keys_5).trans (by decide)
  · exact (congrArg Finset.card normalized_keys_6).trans (by decide)
  · exact (congrArg Finset.card normalized_keys_7).trans (by decide)
  · exact (congrArg Finset.card normalized_keys_8).trans (by decide)
  · exact (congrArg Finset.card normalized_keys_9).trans (by decide)
  · exact (congrArg Finset.card normalized_keys_10).trans (by decide)

private theorem c22RankTwentyW1_root_count_four_index (i : Fin 11) :
    c22RankTwentyW1NormalizedQuarticRootCounts i = 4 → i = 5 ∨ i = 10 := by
  fin_cases i <;> decide

theorem c22RankTwentyW1_normalized_quartic_four_root_masks (m : ZMod 11)
    (h : (c22RankTwentyW1NormalizedQuarticRoots m).card = 4) :
    (m = 5 ∧ c22RankTwentyW1NormalizedQuarticRoots m = {3,7,8,9}) ∨
      (m = 10 ∧ c22RankTwentyW1NormalizedQuarticRoots m = {3,4,5,9}) := by
  obtain ⟨i,rfl⟩ := (ZMod.finEquiv 11).surjective m
  have hIndex := c22RankTwentyW1_root_count_four_index i
    ((c22RankTwentyW1_normalized_quartic_root_table i).symm.trans h)
  rcases hIndex with rfl | rfl
  · have hf : (ZMod.finEquiv 11) (5 : Fin 11) = (5 : ZMod 11) := by decide
    rw [hf]
    exact Or.inl ⟨rfl,normalized_keys_5⟩
  · have hf : (ZMod.finEquiv 11) (10 : Fin 11) = (10 : ZMod 11) := by decide
    rw [hf]
    exact Or.inr ⟨rfl,normalized_keys_10⟩

namespace C22ActualLocalOutputTwoPlane

variable {q : C22ProjectiveRoot} {E : Finset FourierTag22} {P : C22ActualLocalInputTwoPlane q E}

/-- Exact actual one-overlap minority mask in the retained affine chart,
with its corresponding first power sum. -/
theorem w1_actual_normalized_minorMask_two_candidates (C : C22ActualLocalOutputTwoPlane P)
    (hLeft : E.toLeft.card = 11) (hRight : E.toRight.card = 11)
    (hRank : (c22PhysicalProjectiveDecone q).centralRank E = 20)
    (hThree : c22RankTwentyFourierMinoritySize E = 3)
    (hFive : c22RankTwentyCoordinateMinoritySize E = 5)
    (hOverlap : (c22RankTwentyOutputKeyMask E 0 ∩ c22RankTwentyOutputKeyMask E 1).card = 1) :
    ∃ (S : C22RankTwentyW1OutputSites E) (t : Fin 2),
      (c22RankTwentyOutputKeyMask E t).card = 5 ∧
      ((c22RankTwentyW1PowerSum (S.normalizedMinorExclusive t) 1 = 5 ∧
          S.normalizedMinorExclusive t = {3,7,8,9}) ∨
       (c22RankTwentyW1PowerSum (S.normalizedMinorExclusive t) 1 = 10 ∧
          S.normalizedMinorExclusive t = {3,4,5,9})) := by
  obtain ⟨S,t,ht,hCard,h0,h1,hRoots⟩ := C.w1_actual_normalized_minorMask_is_quartic_roots
    hLeft hRight hRank hThree hFive hOverlap
  let T := S.normalizedMinorExclusive t
  let m := c22RankTwentyW1PowerSum T 1
  have hT : c22RankTwentyW1NormalizedQuarticRoots m = T := by
    ext r
    simp only [c22RankTwentyW1NormalizedQuarticRoots,Finset.mem_filter,Finset.mem_univ,true_and,
      ← c22RankTwentyW1MomentQuartic_eval]
    have hR : (c22RankTwentyW1MomentQuartic m).eval r = 0 ↔ r ∈ T := hRoots r
    rw [hR]
    exact ⟨fun h => h.2.2,fun hr => ⟨fun h => h0 (h ▸ hr),fun h => h1 (h ▸ hr),hr⟩⟩
  have hCount : (c22RankTwentyW1NormalizedQuarticRoots m).card = 4 := by
    rw [hT]
    exact hCard
  refine ⟨S,t,ht,?_⟩
  simpa only [hT] using c22RankTwentyW1_normalized_quartic_four_root_masks m hCount

end C22ActualLocalOutputTwoPlane

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
