module

public import BHP8PeakRead
public import BHP8PeakFinite

public section

/- The only frame inputs are exact matrix intertwinings on the
   parametrized image. No hypothesis about the value of a moment. -/
noncomputable section
namespace Butson.EightMoment.PeakBridge

open MeasureTheory
open Butson.EightMoment.Rotation (Input Mat U)

variable {G : Type} [Group G] [TopologicalSpace G]
    {q : ℕ} [NeZero q] {K L M R W J R₂ W₂ J₂ : Mat Cell}

/-- Circle and clock representation of the three invariant seed blocks. -/
structure CircleModel (h : 4 ∣ q) (d : Input K L M R W J R₂ W₂ J₂)
    (A : G →* Mat Cell) where
  /-- Jointly onto angle and clock coordinates for powers of one generator. -/
  c : Coordinates G Circle q
  /-- Coordinates for the first nine-dimensional block of the circle action. -/
  a : SplitFrame K
  /-- Coordinates for the second nine-dimensional block of the circle action. -/
  b : SplitFrame L
  /-- The first block carries three copies of the variable circle rotation. -/
  first_block (g : G) : A g * a.embed = a.embed * copies 1 (turn (c.angle g : ℂ))
  /-- The second block carries three quarter-turn powers with the clock parity sign. -/
  second_block (g : G) : A g * b.embed =
    b.embed * copies (parity (label h (c.tick g))) (turn (quarter (label h (c.tick g))))
  /-- The complementary action depends only on the clock modulo four. -/
  finite (g : G) : A g * M = U^(label h (c.tick g)).val * M

/-- Two rotations and a clock representing the action of all seed twists. -/
structure SpinModel (h : 4 ∣ q) (d : Input K L M R W J R₂ W₂ J₂)
    (A : G →* Mat Cell) where
  /-- Jointly onto pair of rotations and clock coordinate. -/
  c : Coordinates G (SO3 × SO3) q
  /-- Coordinates for the three copies of the first rotation. -/
  a : SplitFrame K
  /-- Coordinates for the three copies of the second rotation. -/
  b : SplitFrame L
  /-- On the first block the action is three copies of the first rotation. -/
  first_block (g : G) : A g * a.embed = a.embed * copies 1 (c.angle g).1.val
  /-- On the second block the second rotation is multiplied by the clock parity sign. -/
  second_block (g : G) : A g * b.embed =
    b.embed * copies (parity (label h (c.tick g))) (c.angle g).2.val
  /-- The complement carries the finite part determined by the clock residue. -/
  finite (g : G) : A g * M = U^(label h (c.tick g)).val * M

variable [CompactSpace G] [ContinuousMul G] [MeasurableSpace G]
    [OpensMeasurableSpace G] [MeasurableMul G]
    (μ : Measure G) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ]
    {D : Type} [Group D] [TopologicalSpace D]

theorem combine_law {h : 4 ∣ q} (c : Coordinates G D q)
    {T : Fin q → ℝ} {w : Fin 4 → ℝ} (fold : Fold h T w)
    (F : G → ℂ) (hf : Continuous F)
    (kernel : Fin 4 → D → ℝ) (hc : ∀ k, Continuous (kernel k))
    (read : ∀ g, F g = ((kernel (label h (c.tick g)) (c.angle g) * T (c.tick g) : ℝ) : ℂ))
    (v : Fin 4 → ℝ) (calc_slice : ∀ k, (∫ g, kernel k (c.angle g) ∂μ) = v k) :
    (∫ g, F g ∂μ) = (gather w v : ℂ) := by
  let V (i : Fin q) (x : D) := kernel (label h i) x * T i
  have cv (i : Fin q) : Continuous (V i) := (hc _).mul continuous_const
  have s (i : Fin q) : (∫ g, V i (c.angle g) ∂μ) = T i * v (label h i) := by
    unfold V
    rw [integral_mul_const, calc_slice, mul_comm]
  refine (Coordinates.complex_mean μ c F hf V cv read).trans ?_
  simp_rw [s]
  exact congrArg (fun x : ℝ => (x : ℂ)) (fold v)

end Butson.EightMoment.PeakBridge
end
