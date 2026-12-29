module

public import BHT1ModelFrame
public import BHT1LiteralRates
public import Mathlib.LinearAlgebra.Dimension.Finrank

import BHT1CompactGroups
import BHT1FixedOnes
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.ProperSpace

public section

/- Both models are computed from the same input H. The large group
   and its actual cyclic subgroup each get their OWN range and chart. -/
namespace Butson.TensorScale.Literal

open MeasureTheory
open Butson.SheetMeasure.Physical (Balanced)
open Micro (Model model_finite model_frame)

/-- Real dimension of the Euclidean model of the paired representation. -/
@[expose] noncomputable def localDim {J : Type} [Fintype J] [DecidableEq J]
    {G : Type*} [Group G] (A : G →* Matrix J J ℂ) : ℕ :=
  Module.finrank ℝ (Model A)

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  {q : ℕ} [NeZero q] {ξ : ℂ}

theorem physical_rates (H : Matrix I I ℂ) (hz : IsPrimitiveRoot ξ q)
    (ht : ∀ i j, H i j ^ q = 1) (h : Balanced H) (hn : 2 ≤ Fintype.card I)
    (a : ∀ r : ℕ, Fin r → I × I) (d : ∀ r : ℕ, Fin r → I) :
    let A := action H hz ht h
    let c := localDim (A.comp (cyclic H hz ht h).subtype)
    let g := localDim A
    ∃ b : ℝ, 0 < b ∧ Sharp (pair H) a c g b ∧
      ((Set.range fun x => (A x).det).Finite →
        Sharp H d c g ((2 : ℝ)^delta c g * b)) := by
  let A := action H hz ht h
  let AC := A.comp (cyclic H hz ht h).subtype
  let V := Model AC
  let W := Model A
  let : CompactSpace (joint H hz ht h) := joint_compact H hz ht h
  let : CompactSpace (cyclic H hz ht h) := cyclic_compact H hz ht h
  let : MeasurableSpace (joint H hz ht h) := borel (joint H hz ht h)
  let : BorelSpace (joint H hz ht h) := ⟨rfl⟩
  let : BorelSpace (cyclic H hz ht h) :=
    inferInstanceAs (BorelSpace ↥(cyclic H hz ht h : Set (joint H hz ht h)))
  let : FiniteDimensional ℝ V := model_finite AC
  let : FiniteDimensional ℝ W := model_finite A
  let : ProperSpace V := FiniteDimensional.proper ℝ V
  let : ProperSpace W := FiniteDimensional.proper ℝ W
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  let : MeasurableSpace W := borel W
  let : BorelSpace W := ⟨rfl⟩
  have ca := action_continuous H hz ht h
  have keep := fixed_ones H hz ht h
  have inj := action_faithful H hz ht h
  have frameG : Nonempty (Local.Frame A W) := model_frame A ca keep inj
  have frameC : Nonempty (Local.Frame AC V) :=
    model_frame AC (fun i j => (ca i j).comp continuous_subtypeVal)
      (fun g => keep g.val) (fun _ _ hEq => Subtype.ext (inj hEq))
  have frames : Charts H hz ht h V W := ⟨frameC,frameG⟩
  exact rates (V := V) (W := W) H hz ht h hn frames a d

end Butson.TensorScale.Literal
