module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.StdBasis

public section

/-! The rank-two Hankel argument for disjoint outputs. A two-dimensional plane of quadratic
residue words annihilates the three Hankel rows. With m_0=1 the first row is a surjective
functional, so its kernel is precisely that plane. The test vectors e_j−m_j e_0 force every
entry m_{i+j} to equal m_i m_j. This concerns the whole plane of residue words; the previous
cap-ten single-relation argument is not an input. The existence of the plane and the three
vanishing tests are explicit premises. No local lattice saturation, C22 support/circuit
exclusion, finite census, or build is asserted. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

/-- A normalized Hankel matrix that annihilates a two-dimensional
plane in a three-coordinate space has the displayed outer-product
entries. This avoids any matrix-rank or minor orientation convention. -/
theorem c22Rank20_hankel_factor_of_two_le_finrank_annihilator
    {K : Type*} [Field K] (m : ℕ → K) (P : Submodule K (Fin 3 → K))
    (hDim : 2 ≤ Module.finrank K P) (h0 : m 0 = 1)
    (hKill : ∀ c ∈ P, ∀ i : Fin 3, (∑ j : Fin 3, c j * m (i.val+j.val)) = 0) :
    ∀ i j : Fin 3, m (i.val+j.val) = m i.val * m j.val := by
  let row (i : Fin 3) := Fintype.linearCombination K (fun j : Fin 3 => m (i.val+j.val))
  have hRow (i : Fin 3) (c : Fin 3 → K) :
      row i c = ∑ j : Fin 3, c j * m (i.val+j.val) := by
    simp only [row,Fintype.linearCombination_apply,smul_eq_mul]
  have hSingle (i j : Fin 3) (a : K) :
      row i (Pi.single j a) = a * m (i.val+j.val) := by
    simp only [row,Fintype.linearCombination_apply_single,smul_eq_mul]
  have hFirstSingle (a : K) : row 0 (Pi.single (0 : Fin 3) a) = a := by
    rw [hSingle]
    simp only [Fin.val_zero,zero_add,h0,mul_one]
  have hSurj : Function.Surjective (row 0) := fun a =>
    ⟨Pi.single (0 : Fin 3) a,hFirstSingle a⟩
  let : FiniteDimensional K (Fin 3 → K) := Module.Finite.of_basis (Pi.basisFun K (Fin 3))
  have hRange : Module.finrank K (row 0).range = 1 := by
    rw [LinearMap.range_eq_top.mpr hSurj,finrank_top,CommSemiring.finrank_self]
  have hDomain : Module.finrank K (Fin 3 → K) = 3 :=
    (Module.finrank_pi K).trans (Fintype.card_fin 3)
  have hNull := LinearMap.finrank_range_add_finrank_ker (row 0)
  rw [hRange,hDomain] at hNull
  have hLe : P ≤ (row 0).ker := by
    intro c hc
    exact LinearMap.mem_ker.mpr ((hRow 0 c).trans (hKill c hc 0))
  have hEq : P = (row 0).ker := Submodule.eq_of_le_of_finrank_le hLe (by omega)
  let c (j : Fin 3) : Fin 3 → K :=
    Pi.single j (1 : K) - Pi.single (0 : Fin 3) (m j.val)
  have hMem (j : Fin 3) : c j ∈ P := by
    rw [hEq]
    apply LinearMap.mem_ker.mpr
    change row 0 (Pi.single j (1 : K)-Pi.single (0 : Fin 3) (m j.val)) = 0
    rw [map_sub,hSingle 0 j 1,hFirstSingle]
    simp only [Fin.val_zero,zero_add,one_mul,sub_self]
  intro i j
  have hZero := (hRow i (c j)).trans (hKill (c j) (hMem j) i)
  change row i (Pi.single j (1 : K)-Pi.single (0 : Fin 3) (m j.val)) = 0 at hZero
  rw [map_sub,hSingle i j 1,hSingle i 0 (m j.val)] at hZero
  simp only [one_mul,Fin.val_zero,add_zero] at hZero
  exact (sub_eq_zero.mp hZero).trans (mul_comm _ _)

/-- The moments through degree four needed by the subsequent shift
and Newton-identities step, with θ=m_1. -/
theorem c22Rank20_hankel_moments_geometric
    {K : Type*} [Field K] (m : ℕ → K) (P : Submodule K (Fin 3 → K))
    (hDim : 2 ≤ Module.finrank K P) (h0 : m 0 = 1)
    (hKill : ∀ c ∈ P, ∀ i : Fin 3, (∑ j : Fin 3, c j * m (i.val+j.val)) = 0) :
    m 2 = (m 1)^2 ∧ m 3 = (m 1)^3 ∧ m 4 = (m 1)^4 := by
  have h := c22Rank20_hankel_factor_of_two_le_finrank_annihilator m P hDim h0 hKill
  have h2 := h 1 1
  have h3 := h 2 1
  have h4 := h 2 2
  change m 2 = m 1 * m 1 at h2
  change m 3 = m 2 * m 1 at h3
  change m 4 = m 2 * m 2 at h4
  refine ⟨by simpa only [pow_two] using h2,?_ ,?_⟩
  · rw [h3,h2]
    ring
  · rw [h4,h2]
    ring

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
