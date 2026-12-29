module

public import RFT41OrdinarySpeed

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary

open Module CategoryTheory CategoryTheory.Limits HomologicalComplex Preadditive
open scoped Classical

universe u

open scoped Simplicial

variable {X Y Z : TopCat.{u}}

variable (d k : ℕ)

theorem station_first : station.{u} d k 0 = 𝟙 _ := by
  apply TopCat.ext
  intro x
  change slide d (tick k 0 0) x = x
  rw [tick_first, slide_zero]

theorem station_last (x : simplexQ.{u} d) : station d k (k + 1) x = vertexQ d := by
  change slide d (tick k (k + 1) 0) x = _
  rw [tick_last, slide_one]

theorem strip_start (i : ℕ) :
    side (simplexQ.{u} d) 0 ≫ strip d k i = station d k i := by
  exact TopCat.ext fun _ => rfl

theorem strip_finish (i : ℕ) :
    side (simplexQ.{u} d) 1 ≫ strip d k i = station d k (i + 1) := by
  apply TopCat.ext
  intro x
  change slide d (tick k i 1) x = slide d (tick k (i + 1) 0) x
  rw [tick_step]

/-- The run with j steps completed, on degree n. -/
@[expose] noncomputable def runPrism (d k n : ℕ) :
    ℕ → (cq (simplexQ.{u} d) n →ₗ[ℚ] cq (simplexQ.{u} d) (n + 1)) := fun j =>
  match j with
  | 0 => 0
  | j + 1 => runPrism d k n j + sweep (strip d k j) n

/-- Prism accumulated over all subdivision intervals. -/
noncomputable abbrev completeQ (n : ℕ) :
    cq (simplexQ.{u} d) n →ₗ[ℚ] cq (simplexQ.{u} d) (n + 1) :=
  runPrism d k n (k + 1)

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary
