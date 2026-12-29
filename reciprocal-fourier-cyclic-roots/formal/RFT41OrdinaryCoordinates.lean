module

public import RFT41OrdinaryEventually
public import Mathlib.AlgebraicTopology.TopologicalSimplex

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary

open Module CategoryTheory CategoryTheory.Limits HomologicalComplex Preadditive Convexity
open scoped Classical

universe u

open scoped Simplicial

variable {X Y Z : TopCat.{u}}

/-- Real standard simplex with the specified vertex set. -/
abbrev bodyQ (n : ℕ) := StdSimplex ℝ (Fin (n + 1))

/-- Forget the universe lift on a point of the standard simplex. -/
noncomputable abbrev lowerQ (n : ℕ) (x : simplexQ.{u} n) : bodyQ n :=
  (x : ULift.{u} (bodyQ n)).down

/-- Lift a point of the real standard simplex to the working universe. -/
noncomputable abbrev raiseQ (n : ℕ) (x : bodyQ n) : simplexQ.{u} n :=
  ULift.up x

/-- First vertex of the lifted standard simplex. -/
noncomputable abbrev vertexQ (n : ℕ) : simplexQ.{u} n :=
  raiseQ n (.single 0)

/-- Barycentric coordinate of a point in the lifted simplex. -/
noncomputable abbrev coQ (n : ℕ) (x : simplexQ.{u} n) (i : Fin (n + 1)) : ℝ :=
  (lowerQ n x).weights i

theorem coQ_ext {n : ℕ} (x y : simplexQ.{u} n)
    (h : ∀ i, coQ n x i = coQ n y i) : x = y := by
  apply ULift.ext
  exact (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).injective (funext h)

theorem coQ_lo {n : ℕ} (x : simplexQ.{u} n) (i : Fin (n + 1)) :
    0 ≤ coQ n x i := (lowerQ n x).nonneg i

theorem coQ_hi {n : ℕ} (x : simplexQ.{u} n) (i : Fin (n + 1)) :
    coQ n x i ≤ 1 := (lowerQ n x).weights_apply_le_one i

theorem coQ_cont (n : ℕ) (i : Fin (n + 1)) :
    Continuous (fun x : simplexQ.{u} n => coQ n x i) :=
  (StdSimplex.continuous_weights_apply ℝ i).comp
    (show Continuous (lowerQ.{u} n) from continuous_uliftDown)

theorem continuous_to_simplex {M : Type*} [TopologicalSpace M] (n : ℕ)
    (f : M → simplexQ.{u} n) (h : ∀ i, Continuous (fun p => coQ n (f p) i)) :
    Continuous f := by
  have hl : Continuous (fun p => lowerQ n (f p)) := by
    rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).continuous_iff]
    exact continuous_pi h
  exact continuous_uliftUp.comp hl

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary
