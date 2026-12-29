module

public import BHT1VelocityProjection
public import BHT1TensorStatement
import BHT1TensorSolution

public section

noncomputable section
namespace BHT1FourierWitness

open Butson.TensorScale
open Butson.TensorScale.Literal

/-- The order-two Fourier board, false first on both axes. -/
def board : Matrix Bool Bool ℂ :=
  Matrix.of fun i j => if i = true ∧ j = true then -1 else 1

theorem power_two (i j : Bool) : board i j ^ 2 = 1 := by
  cases i <;> cases j <;> norm_num [board]

theorem orthogonal :
    board * board.conjTranspose = (Fintype.card Bool : ℂ) • (1 : Matrix Bool Bool ℂ) := by
  have sites : (Finset.univ : Finset Bool) = {false, true} := by decide
  have two : Fintype.card Bool = 2 := by decide
  apply Matrix.ext
  intro i j
  cases i <;> cases j <;>
    norm_num [Matrix.mul_apply, sites, two, Matrix.one_apply, board]

/-- The origin at each actual paired word length, including the empty one. -/
def origin : ∀ r : ℕ, Fin r → Bool × Bool := fun r => Function.const (Fin r) (false, false)

/-- A closed instance of the paired index law. No finite-determinant premise. -/
theorem two :
    board false false = 1 ∧ board true true = -1 ∧
    (let hz := Complex.isPrimitiveRoot_exp 2 (by decide)
     let hb := balance_of_bh board (by decide : (0 : ℕ) < 2)
       (by decide : 2 ≤ Fintype.card Bool) power_two orthogonal
     Indexed (cyclic board hz power_two hb) (pair board) origin) := by
  refine ⟨by simp [board], by simp [board], ?_⟩
  exact (velocity_index_from_rates Bool 2 board (by decide) (by decide)
    power_two orthogonal).1.1 origin

/-- The same order-two Fourier board instantiates the bare printed tensor law. -/
theorem printed_two :
    board false false = 1 ∧ board true true = -1 ∧
    BHT1TensorStatement.Indexed
      (BHT1TensorStatement.cyclic 2 board (BHT1TensorStatement.joint 2 board))
      (BHT1TensorStatement.pair board) origin := by
  refine ⟨two.1, two.2.1, ?_⟩
  have native := (BHT1TensorStatement.Solution.printed_claim
    Bool 2 board (by decide) (by decide) power_two orthogonal).1.1 origin
  have conforming := (BHT1TensorStatement.Solution.answer
    Bool 2 board (by decide) (by decide) power_two orthogonal).1.1 origin
  exact ⟨native.1, conforming.2⟩

end BHT1FourierWitness
