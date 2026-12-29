module

public import BHT1LiteralIndex
public import BHT1FramedRate
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import BHT1GroupRates
import BHT1CompactGroups
import BHT1FixedOnes
import BHC5NormalizedHaar

public section

/- Conditional rate endpoint on the same physical groups as the
   chart-free index theorem. No chart is postulated as an instance. -/
namespace Butson.TensorScale.Literal

open Filter MeasureTheory
open Butson.SheetMeasure
open Physical (Balanced)
open LocalVolume (uniform)

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  {q : ℕ} [NeZero q] {ξ : ℂ}

/-- Both shares have coefficient `b` at half the group dimension difference. -/
@[expose] def Sharp (H : Matrix I I ℂ) (a : ∀ r : ℕ, Fin r → I) (c g : ℕ) (b : ℝ) : Prop :=
  let X := full Complex.ofRealHom H
  let Y := full (Rat.castHom ℂ) H
  let X' := primed Complex.ofRealHom H a
  let Y' := primed (Rat.castHom ℂ) H a
  (∀ᶠ r in atTop, 0 < X r ∧ 0 < X' r) ∧
    Law (delta c g) (fun r => Y r / X r) b ∧ Law (delta c g) (fun r => Y' r / X' r) b

/-- Existence of normalized local frames for the cyclic and joint representations. -/
@[expose] def Charts (H : Matrix I I ℂ) (hz : IsPrimitiveRoot ξ q) (ht : ∀ i j, H i j ^ q = 1)
    (h : Balanced H) (V W : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [MeasurableSpace W] : Prop :=
  letI : MeasurableSpace (joint H hz ht h) := borel (joint H hz ht h)
  Nonempty (Local.Frame ((action H hz ht h).comp (cyclic H hz ht h).subtype) V) ∧
  Nonempty (Local.Frame (action H hz ht h) W)

theorem rates {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [ProperSpace V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [ProperSpace W] [MeasurableSpace W] [BorelSpace W]
    (H : Matrix I I ℂ) (hz : IsPrimitiveRoot ξ q) (ht : ∀ i j, H i j ^ q = 1)
    (h : Balanced H) (hn : 2 ≤ Fintype.card I) (frames : Charts H hz ht h V W)
    (a : ∀ r : ℕ, Fin r → I × I) (d : ∀ r : ℕ, Fin r → I) :
    let c := Module.finrank ℝ V
    let g := Module.finrank ℝ W
    ∃ b : ℝ, 0 < b ∧ Sharp (pair H) a c g b ∧
      ((Set.range fun x => (action H hz ht h x).det).Finite →
        Sharp H d c g ((2 : ℝ)^delta c g * b)) := by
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
  let : MeasurableMul₂ (joint H hz ht h) := ⟨continuous_mul.measurable⟩
  let : MeasurableInv (joint H hz ht h) := ⟨continuous_inv.measurable⟩
  let : SecondCountableTopology (cyclic H hz ht h) :=
    inferInstanceAs (SecondCountableTopology ↥(cyclic H hz ht h : Set (joint H hz ht h)))
  let : MeasurableMul₂ (cyclic H hz ht h) := ⟨continuous_mul.measurable⟩
  let : MeasurableInv (cyclic H hz ht h) := ⟨continuous_inv.measurable⟩
  obtain ⟨⟨FC⟩,⟨FG⟩⟩ := frames
  have card : Fintype.card (I × I) = Fintype.card I ^ 2 := by rw [Fintype.card_prod,pow_two]
  obtain ⟨b,hb,p,o⟩ := Local.both_rates (cyclic H hz ht h)
    (uniform (cyclic H hz ht h)) (uniform (joint H hz ht h)) (action H hz ht h)
    (action_continuous H hz ht h) (action_unitary H hz ht h) (fixed_vector H hz ht h)
    (action_faithful H hz ht h) FC FG hn card
  refine ⟨b,hb,?_,fun finite => ?_⟩
  · obtain ⟨x,y⟩ := paired_ranks H hz ht h
    simp only [Sharp,paired_cut Complex.ofRealHom h a,paired_cut (Rat.castHom ℂ) h a,x,y]
    exact ⟨p.denominators,p.full,p.dephased⟩
  · obtain ⟨x,y⟩ := ordinary_ranks H hz ht h
    have e := o finite
    simp only [Sharp,cut_read Complex.ofRealHom h d,cut_read (Rat.castHom ℂ) h d,x,y]
    exact ⟨e.denominators,e.full,e.dephased⟩

end Butson.TensorScale.Literal
