module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.StdBasis

public section

/-! The char-zero side of the rank-two disjoint-output seam needs two independent original
coefficient directions, not just a single vanishing Gauss combination. In a three-coordinate
space, two rows that annihilate the same two-dimensional plane have zero cross product at any
nonzero pivot of the first row. This is generic finite-dimensional linear algebra. No actual
cyclic-mask, interpolation, modulation, or Gauss hypothesis is hidden in the statement. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

theorem c22Rank20_crossProduct_eq_of_twoPlane
    {K : Type*} [Field K] (a b : Fin 3 → K)
    (P : Submodule K (Fin 3 → K)) (hDim : 2 ≤ Module.finrank K P)
    (i j : Fin 3) (hPivot : a i ≠ 0)
    (ha : ∀ c ∈ P, (∑ k : Fin 3, c k * a k) = 0)
    (hb : ∀ c ∈ P, (∑ k : Fin 3, c k * b k) = 0) :
    a i * b j = a j * b i := by
  let A := Fintype.linearCombination K a
  let B := Fintype.linearCombination K b
  have hSurj : Function.Surjective A := by
    intro x
    refine ⟨Pi.single i (x/a i),?_⟩
    simp only [A,Fintype.linearCombination_apply_single,smul_eq_mul,div_mul_cancel₀ _ hPivot]
  let : FiniteDimensional K (Fin 3 → K) := Module.Finite.of_basis (Pi.basisFun K (Fin 3))
  have hRange : Module.finrank K A.range = 1 := by
    rw [LinearMap.range_eq_top.mpr hSurj,finrank_top,CommSemiring.finrank_self]
  have hDomain : Module.finrank K (Fin 3 → K) = 3 :=
    (Module.finrank_pi K).trans (Fintype.card_fin 3)
  have hNull := LinearMap.finrank_range_add_finrank_ker A
  rw [hRange,hDomain] at hNull
  have hLe : P ≤ A.ker := by
    intro c hc
    apply LinearMap.mem_ker.mpr
    simpa only [A,Fintype.linearCombination_apply,smul_eq_mul] using ha c hc
  have hEq : P = A.ker := Submodule.eq_of_le_of_finrank_le hLe (by omega)
  let c : Fin 3 → K := Pi.single j (a i) - Pi.single i (a j)
  have hc : c ∈ P := by
    rw [hEq]
    apply LinearMap.mem_ker.mpr
    change A (Pi.single j (a i)-Pi.single i (a j)) = 0
    simp only [map_sub,A,Fintype.linearCombination_apply_single,smul_eq_mul,
      mul_comm (a i) (a j),sub_self]
  have hZero : B c = 0 := by
    simpa only [B,Fintype.linearCombination_apply,smul_eq_mul] using hb c hc
  change B (Pi.single j (a i)-Pi.single i (a j)) = 0 at hZero
  simp only [map_sub,B,Fintype.linearCombination_apply_single,smul_eq_mul] at hZero
  exact sub_eq_zero.mp hZero

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
