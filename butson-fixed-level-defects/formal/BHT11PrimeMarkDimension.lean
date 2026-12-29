module

public import BHT11PrimeMarkSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Data.Fintype.Card
import BHT11PrimeMarkCoordinates
import Mathlib.LinearAlgebra.Dimension.Constructions

public section

namespace BHT11Prime.MarkCut
variable {I K : Type} [Field K]

/-- Read a matrix in a subspace as a function of a pair of indices. -/
def flatten (L : Submodule K (Matrix I I K)) : ↥L →ₗ[K] (I × I → K) where
  toFun X t := X.val t.1 t.2
  map_add' := by intro X Y; rfl
  map_smul' := by intro c X; rfl

variable [Fintype I]

theorem finite (L : Submodule K (Matrix I I K)) : FiniteDimensional K ↥L := by
  apply FiniteDimensional.of_injective (flatten L)
  intro X Y h
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  exact congrFun h (i,j)

theorem size (K : Type) [Field K] (b : I) :
    Module.finrank K (Parameters K b) = 2 * Fintype.card I - 1 := by
  classical
  have off : Fintype.card {j : I // ¬ j = b} = Fintype.card I - 1 := by
    rw [Fintype.card_subtype_compl (fun j : I => j = b), Fintype.card_subtype_eq]
  unfold Parameters
  rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi, off]
  rw [two_mul]
  cases Fintype.card I <;> rfl

theorem cut (L : Submodule K (Matrix I I K)) (σ : K →+* ℂ) (H : Matrix I I ℂ)
    (law : ∀ X, X ∈ L ↔ Ordered σ H X) (gram : OffGram H) (a b : I) :
    Module.finrank K ↥L = (2 * Fintype.card I - 1) + Module.finrank K ↥(marked L a b) := by
  classical
  have inside (c : Parameters K b) : strips b c ∈ L :=
    (law _).2 (gauge_ordered σ gram b c)
  let : FiniteDimensional K ↥(marked L a b) := finite (marked L a b)
  rw [← (coordinates L a b inside).finrank_eq, Module.finrank_prod, size K b]

end BHT11Prime.MarkCut
