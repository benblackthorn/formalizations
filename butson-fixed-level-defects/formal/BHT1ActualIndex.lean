module

public import BHT1LiteralIndex

import BHT1CompactGroups
import BHC5NormalizedHaar
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

public section

/- Specialization of the paired index and equality law. The full and
   anchored defects have no topology or moment parameters. -/
namespace Butson.TensorScale.Literal

open Filter MeasureTheory
open scoped Topology
open Butson.SheetMeasure
open Physical (Balanced)
open LocalVolume (uniform)

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  {q : ℕ} [NeZero q] {ξ : ℂ}

theorem paired_bh (H : Matrix I I ℂ) (hz : IsPrimitiveRoot ξ q)
    (ht : ∀ i j, H i j ^ q = 1) (h : Balanced H)
    (hn : 2 ≤ Fintype.card I) (a : ∀ r : ℕ, Fin r → I × I) :
    let C := cyclic H hz ht h
    let X := full Complex.ofRealHom (pair H)
    let Y := full (Rat.castHom ℂ) (pair H)
    let X' := primed Complex.ofRealHom (pair H) a
    let Y' := primed (Rat.castHom ℂ) (pair H) a
    (∀ r, 0 < X r) ∧ (∀ᶠ r in atTop, 0 < X' r) ∧
    Tendsto (fun r => Y r / X r) atTop (𝓝 ((C.index : ℝ)⁻¹)) ∧
    Tendsto (fun r => Y' r / X' r) atTop (𝓝 ((C.index : ℝ)⁻¹)) ∧
    ((∀ r : ℕ, 0 < r → X r = Y r) ↔ C = ⊤) ∧
    ((∀ r : ℕ, 0 < r → X' r = Y' r) ↔ C = ⊤) := by
  let : CompactSpace (joint H hz ht h) := joint_compact H hz ht h
  let : CompactSpace (cyclic H hz ht h) := cyclic_compact H hz ht h
  let : SecondCountableTopology (joint H hz ht h) := joint_second H hz ht h
  let : MeasurableSpace (joint H hz ht h) := borel (joint H hz ht h)
  let : BorelSpace (joint H hz ht h) := ⟨rfl⟩
  let : BorelSpace (cyclic H hz ht h) :=
    inferInstanceAs (BorelSpace ↥(cyclic H hz ht h : Set (joint H hz ht h)))
  let : MeasurableMul (joint H hz ht h) := inferInstance
  let : MeasurableMul (cyclic H hz ht h) := inferInstance
  let : IsProbabilityMeasure (uniform (joint H hz ht h)) :=
    LocalVolume.probability (joint H hz ht h)
  let : Measure.IsMulLeftInvariant (uniform (joint H hz ht h)) :=
    LocalVolume.left (joint H hz ht h)
  let : IsProbabilityMeasure (uniform (cyclic H hz ht h)) :=
    LocalVolume.probability (cyclic H hz ht h)
  let : Measure.IsMulLeftInvariant (uniform (cyclic H hz ht h)) :=
    LocalVolume.left (cyclic H hz ht h)
  exact paired_index H hz ht h (uniform (cyclic H hz ht h))
    (uniform (joint H hz ht h)) hn a

end Butson.TensorScale.Literal
