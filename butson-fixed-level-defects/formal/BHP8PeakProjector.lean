module

public import BHC5HaarProjector
public import Mathlib.Topology.DenseEmbedding
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

public section

/- One dense word, one finite-dimensional representation. No faithfulness
   of the power representation or rank assumption is needed. -/
noncomputable section
namespace Butson.EightMoment.PeakBridge

open MeasureTheory
open Butson.SheetMeasure.Moments (fixed fixed_trace)

variable {G U X : Type} [Group G] [Fintype X] [DecidableEq X]

/-- Multiply generators in list order, sending the empty word to the identity. -/
@[expose] def denseWord {I : Type} (gen : I → G) : List I → G
  | [] => 1
  | a :: xs => gen a * denseWord gen xs

variable [TopologicalSpace G]

theorem fixed_on_word {S : Set U} (gen : S → G) (hd : DenseRange (denseWord gen))
    (A : G →* Matrix X X ℂ) (ca : ∀ i j, Continuous fun g => A g i j)
    (M : U → Matrix X X ℂ) (hg : ∀ u : S, A (gen u) = M u.val)
    (P : Submodule ℂ (X → ℂ))
    (hp : ∀ v, v ∈ P ↔ ∀ u ∈ S, (M u).mulVec v = v) :
    P = fixed A := by
  apply Submodule.ext
  intro v
  rw [hp, Butson.SheetMeasure.Moments.mem_fixed]
  constructor
  · intro hv
    have w (xs : List S) : (A (denseWord gen xs)).mulVec v = v := by
      induction xs with
      | nil => rw [denseWord, map_one, Matrix.one_mulVec]
      | cons a xs ih =>
        rw [denseWord, map_mul, ← Matrix.mulVec_mulVec, ih, hg]
        exact hv a.val a.property
    have c : Continuous (fun g => (A g).mulVec v) :=
      (continuous_matrix (f := fun g => A g) ca).matrix_mulVec (B := fun _ => v) continuous_const
    have e : (fun g => (A g).mulVec v) = fun _ => v :=
      hd.equalizer c continuous_const (funext w)
    exact fun g => congrFun e g
  · intro hv u hu
    rw [← hg ⟨u,hu⟩]
    exact hv _

variable [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G] [MeasurableMul G]
  (μ : Measure G) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ]

theorem word_projector {S : Set U} (gen : S → G) (hd : DenseRange (denseWord gen))
    (A : G →* Matrix X X ℂ) (ca : ∀ i j, Continuous fun g => A g i j)
    (M : U → Matrix X X ℂ) (hg : ∀ u : S, A (gen u) = M u.val)
    (P : Submodule ℂ (X → ℂ))
    (hp : ∀ v, v ∈ P ↔ ∀ u ∈ S, (M u).mulVec v = v) :
    (Module.finrank ℂ P : ℂ) = ∫ g, (A g).trace ∂μ := by
  rw [fixed_on_word gen hd A ca M hg P hp]
  exact (fixed_trace μ A ca).trans (Butson.SheetMeasure.average_eq_integral μ _)

omit [Group G] [TopologicalSpace G] [CompactSpace G] [OpensMeasurableSpace G]
  [MeasurableMul G] [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ] in
theorem normalized (n r : ℕ) (f : G → ℂ)
    (h : (n : ℂ) = ∫ g, f g ∂μ) :
    (((n : ℝ)/36^r : ℝ) : ℂ) = ∫ g, f g / (36 : ℂ)^r ∂μ := by
  rw [integral_div, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast, h]
  norm_num

theorem read_moment {d r : ℕ} {z : ℂ} {x : ℝ}
    (rank : (((d : ℝ) / 36^r : ℝ) : ℂ) = z) (push : z = (x : ℂ)) :
    (d : ℝ) / 36^r = x :=
  Complex.ofReal_injective (rank.trans push)

end Butson.EightMoment.PeakBridge
end
