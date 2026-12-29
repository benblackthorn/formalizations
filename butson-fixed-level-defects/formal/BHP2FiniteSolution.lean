module

public import BHP2FiniteStatement
import BHP2PrintedLevels
import BHT1TensorGenerators
import BHT1TensorCoordinates

public section

namespace BHP2Finite.Printed.Solution
open Butson.TensorScale
open Butson.SheetMeasure.Moments (tensor)
open BHMain.Plant.Fourier (H)
open BHT1TensorStatement.Solution (same_joint same_cyclic same_power same_full)

private theorem read_rank {I K : Type} [Fintype I] [DecidableEq I] [Field K]
    (σ : K →+* ℂ) (A : Matrix I I ℂ) (r : ℕ) :
    (BHT11Amplify.full σ (tensor r A) : ℝ) = Literal.full σ A r := by
  calc
    _ = (BHT11Amplify.full σ (BHT1TensorStatement.power A r) : ℝ) :=
      congrArg (fun M : Matrix (Fin r → I) (Fin r → I) ℂ =>
        (BHT11Amplify.full σ M : ℝ)) (same_power A r).symm
    _ = BHT1TensorStatement.full σ A r := rfl
    _ = _ := congrFun (same_full σ A) r

private theorem on_board {k : ℕ} [NeZero k] {ζ : ℂ} (hz : IsPrimitiveRoot ζ k)
    {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (A : Matrix I I ℂ) (r : ℕ) (h : Series.limited hz (tensor r A)) :
    realized k (Literal.full (Rat.castHom ℂ) A r / Literal.full Complex.ofRealHom A r) := by
  obtain ⟨least, ht, hb, fg, fc⟩ := h
  let B := tensor r A
  have had : BHT11Amplify.hadamard B :=
    ⟨hb.flat, fun i => (hb.rows i i).trans (ite_eq_left rfl),
      fun i j ne => (hb.rows i j).trans (ite_eq_right ne)⟩
  have jointFinite : Finite ↥(BHT1TensorStatement.joint k B) := by
    rw [same_joint B hz ht hb]
    exact fg
  have firstFinite :
      Finite ↥(BHT1TensorStatement.cyclic k B (BHT1TensorStatement.joint k B)) := by
    rw [same_joint B hz ht hb, same_cyclic B hz ht hb]
    exact fc
  refine ⟨Fin r → I, inferInstance, inferInstance, inferInstance, B, ht, had, least,
    jointFinite, firstFinite, ?_⟩
  exact congrArg₂ (fun x y : ℝ => x / y)
    (read_rank (Rat.castHom ℂ) A r).symm (read_rank Complex.ofRealHom A r).symm

private theorem project (m : ℕ) (g : Series.multiples m) : atMultiples m := by
  intro k nk d
  obtain ⟨ζ, hz, P, valid, limits⟩ := g k d
  obtain ⟨h, r, pos, limit, _⟩ := limits (fun _ _ _ => 0)
  let A := fun i => Literal.pair (H (P i) ζ)
  refine ⟨fun n => Literal.full (Rat.castHom ℂ) (A (h n)) (r n) /
    Literal.full Complex.ofRealHom (A (h n)) (r n), limit, ?_⟩
  intro n
  have hr : 0 < r n := lt_of_le_of_lt (Nat.zero_le n) (pos n).1
  exact on_board hz (A (h n)) (r n) ((valid (h n)).2 (r n) hr)

theorem printed_claim :
    (∀ (m : ℕ) [NeZero m] (u : (ZMod m)ˣ),
      (Nat.gcd ((u : ZMod m).val - 1) m : ℝ) < Real.sqrt (m : ℝ) →
      Nat.gcd ((u : ZMod m).val ^ 2 - 1) m < m → atMultiples m) ∧
    (∀ p : ℕ, p.Prime → 5 ≤ p → atMultiples p) ∧ atMultiples 9 := by
  refine ⟨?_, ?_, project 9 Series.nine⟩
  · intro m nm u _ second
    exact project m (Series.printed u second)
  · intro p hp lower
    exact project p (Series.prime_levels hp lower)

theorem answer : claim :=
  printed_claim

/-- The printed prime branch gives an actual family at the proper multiple ten. -/
theorem printed_five_at_ten :
    ∃ x : (ℕ → ℝ), Filter.Tendsto x Filter.atTop (nhds (0 : ℝ)) ∧
      (∀ n : ℕ, realized 10 (x n)) := by
  exact printed_claim.2.1 5 (by decide) (by decide) 10 (by decide)

/-- The conformance theorem realizes the nine branch at the proper multiple eighteen. -/
theorem conformance_nine_at_eighteen :
    ∃ x : (ℕ → ℝ), Filter.Tendsto x Filter.atTop (nhds (0 : ℝ)) ∧
      (∀ n : ℕ, realized 18 (x n)) := by
  exact answer.2.2 18 (by decide)

/-- At modulus 21 the unit four has inverse sixteen and both printed gcds are three. -/
theorem unit_at_forty_two :
    ∃ x : ℕ → ℝ, Filter.Tendsto x Filter.atTop (nhds 0) ∧ ∀ n, realized 42 (x n) := by
  let u : (ZMod 21)ˣ := ⟨4, 16, by decide, by decide⟩
  have first : (Nat.gcd ((u : ZMod 21).val - 1) 21 : ℝ) < Real.sqrt (21 : ℝ) := by
    rw [show Nat.gcd ((u : ZMod 21).val - 1) 21 = 3 by decide]
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  exact printed_claim.1 21 u first (by decide) 42 (by decide)

/-- The level-nine branch supplies a family at its proper multiple twenty-seven. -/
theorem nine_at_twenty_seven :
    ∃ x : ℕ → ℝ, Filter.Tendsto x Filter.atTop (nhds 0) ∧ ∀ n, realized 27 (x n) :=
  printed_claim.2.2 27 (by decide)

end BHP2Finite.Printed.Solution
