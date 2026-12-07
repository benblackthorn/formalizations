-- Modified for the Hadamard counting supplement to resolve Lean build warnings.
-- Modified from the upstream source for Lean 4.36 module compatibility.

module
-- Modified for Lean 4.36.0 and its Mathlib release by Benedek Blackthorn.

public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

namespace Commons.Analysis.InnerProductSpace

open scoped Real Topology _root_.Commons.Analysis.InnerProductSpace

noncomputable section

/-- Evaluation at the unique element `0 : Fin 1` is a linear isometric equivalence
`EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ`. -/
def finOneIso : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toLinearEquiv :=
    (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).trans (LinearEquiv.funUnique (Fin 1) ℝ ℝ)
  norm_map' := by
    intro x
    have hnn : ‖x‖₊ = ‖x (0 : Fin 1)‖₊ := by
      rw [PiLp.nnNorm_eq_of_L2]
      rw [Finset.sum_eq_single (0 : Fin 1)]
      · simp
      · intro b _ hb
        exact absurd (Subsingleton.elim b 0) hb
      · intro h
        exact absurd (Finset.mem_univ _) h
    have hnorm : ‖x (0 : Fin 1)‖ = ‖x‖ := by
      calc ‖x (0 : Fin 1)‖ = ↑‖x (0 : Fin 1)‖₊ := (coe_nnNorm _).symm
        _ = ↑‖x‖₊ := by rw [← hnn]
        _ = ‖x‖ := coe_nnNorm _
    change ‖(LinearEquiv.funUnique (Fin 1) ℝ ℝ)
      ((WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)) x)‖ = ‖x‖
    rw [LinearEquiv.funUnique_apply]
    simp only [WithLp.coe_linearEquiv]
    rw [Fin.default_eq_zero]
    exact hnorm

/-- `EuclideanSpace ℝ (Fin (n+1))` is linearly isometric to the `L²` product
`WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)`. The equivalence reindexes the coordinates
into `Fin n ⊕ Fin 1` via `finSumFinEquiv`, applies the `L²` product splitting for a sum
of index types, and evaluates the second factor at its unique coordinate via `finOneIso`. -/
theorem euclidean_split_isometry (n : ℕ) :
    Nonempty (EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)) := by
  refine ⟨?_⟩
  let e : Fin (n + 1) ≃ Fin n ⊕ Fin 1 := (finSumFinEquiv (m := n) (n := 1)).symm
  let reindex : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n ⊕ Fin 1) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  let split : EuclideanSpace ℝ (Fin n ⊕ Fin 1) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)) :=
    PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin n ⊕ Fin 1 => ℝ)
  let congr : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) :=
    LinearIsometryEquiv.withLpProdCongr 2
      (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))) finOneIso
  exact (reindex.trans split).trans congr

end

end Commons.Analysis.InnerProductSpace
