module

public import BHP8PeakModels
public import BHP8PeakHaar
public import Mathlib.Data.ZMod.Units

import BHC5OrdinaryTrace
import Mathlib.Topology.Algebra.Monoid

public section

/- Forget one external dial on the same compact source. The four
   component labels still occur with every continuous coordinate. -/
noncomputable section
namespace Butson.EightMoment.PeakBridge

open MeasureTheory
open Butson.EightMoment.Rotation (Input Mat)
open Butson.SheetMeasure.Moments (tensor tensor_trace)
open Butson.TensorScale.Literal.Bridge (holding mem_holding)

variable {G : Type} [Group G] [TopologicalSpace G]
    {q : ℕ} [NeZero q] {K L M R W J R₂ W₂ J₂ : Mat Cell}
    {d : Input K L M R W J R₂ W₂ J₂} {A : G →* Mat Cell}

/-- Retain the angle and reduce the cyclic exponent modulo four. -/
def Coordinates.toFour {D : Type} [Group D] [TopologicalSpace D]
    (c : Coordinates G D q) (h : 4 ∣ q) : Coordinates G D 4 where
  angle := c.angle
  cont := c.cont
  tick g := label h (c.tick g)
  open_tick s := c.open_tick (label h ⁻¹' s)
  step a b := by rw [c.step, map_add]
  cover x k := by
    have t : 4 ≤ q := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) h
    let y : Fin q := ⟨k.val,lt_of_lt_of_le k.isLt t⟩
    obtain ⟨g,hg,ht⟩ := c.cover x y
    refine ⟨g,hg,?_⟩
    rw [ht]
    exact Fin.ext (Nat.mod_eq_of_lt k.isLt)

/-- Reduce the finite coordinate of the circle representation to its four central labels. -/
def CircleModel.toFour {h : 4 ∣ q} (m : CircleModel h d A) :
    CircleModel (dvd_refl 4) d A where
  c := m.c.toFour h
  a := m.a
  b := m.b
  first_block := m.first_block
  second_block g := by rw [label_four]; exact m.second_block g
  finite g := by rw [label_four]; exact m.finite g

/-- Reduce the finite coordinate of the two-rotation representation modulo four. -/
def SpinModel.toFour {h : 4 ∣ q} (m : SpinModel h d A) :
    SpinModel (dvd_refl 4) d A where
  c := m.c.toFour h
  a := m.a
  b := m.b
  first_block := m.first_block
  second_block g := by rw [label_four]; exact m.second_block g
  finite g := by rw [label_four]; exact m.finite g

omit [NeZero q] in
theorem one_lifts (h : 8 ∣ q) (v : (ZMod 8)ˣ) :
    v ∈ ({1} : Set (ZMod 8)ˣ) ↔ ∃ u ∈ ({1} : Set (ZMod q)ˣ), ZMod.unitsMap h u = v := by
  constructor
  · intro hv
    change v = 1 at hv
    exact ⟨1, rfl, (map_one (ZMod.unitsMap h)).trans hv.symm⟩
  · rintro ⟨u,hu,hv⟩
    change u = 1 at hu
    change v = 1
    rw [← hv, hu, map_one]

theorem all_lift (h : 8 ∣ q) (v : (ZMod 8)ˣ) :
    v ∈ (Set.univ : Set (ZMod 8)ˣ) ↔
      ∃ u ∈ (Set.univ : Set (ZMod q)ˣ), ZMod.unitsMap h u = v := by
  obtain ⟨u,hu⟩ := ZMod.unitsMap_surjective h v
  exact ⟨fun _ => ⟨u,Set.mem_univ _,hu⟩, fun _ => Set.mem_univ _⟩

variable [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G] [MeasurableMul G]
    (μ : Measure G) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ]

omit [NeZero q] in
theorem projected_average (h : 8 ∣ q) {S : Set (ZMod q)ˣ} (S₀ : Set (ZMod 8)ˣ)
    (lift : ∀ v, v ∈ S₀ ↔ ∃ u ∈ S, ZMod.unitsMap h u = v)
    (gen : S → G) (hd : DenseRange (denseWord gen))
    (A : G →* Mat Cell) (ca : ∀ i j, Continuous fun g => A g i j)
    (hg : ∀ u, A (gen u) = B (ZMod.unitsMap h u.val)) (r : ℕ) :
    (((Module.finrank ℂ (holding B S₀ r) : ℝ) / 36^r : ℝ) : ℂ) =
      ∫ g, ((A g).trace / 36)^r ∂μ := by
  have mem (x : (Fin r → Cell) → ℂ) :
      x ∈ holding B S₀ r ↔
        ∀ u ∈ S, (tensor r (B (ZMod.unitsMap h u))).mulVec x = x := by
    rw [mem_holding]
    constructor
    · exact fun hx u hu => hx _ ((lift _).mpr ⟨u,hu,rfl⟩)
    · intro hx v hv
      obtain ⟨u,hu,rfl⟩ := (lift v).mp hv
      exact hx u hu
  have ct : ∀ i j, Continuous fun g => tensor r (A g) i j := by
    intro i j
    change Continuous (fun g => ∏ t : Fin r, A g (i t) (j t))
    exact continuous_finsetProd (f := fun t g => A g (i t) (j t)) Finset.univ
      (fun t _ => ca _ _)
  have e := word_projector μ gen hd ((tensor r).comp A) ct
    (fun u => tensor r (B (ZMod.unitsMap h u))) (fun u => congrArg (tensor r) (hg u))
    (holding B S₀ r) mem
  change (Module.finrank ℂ (holding B S₀ r) : ℂ) = ∫ g, (tensor r (A g)).trace ∂μ at e
  simp only [tensor_trace] at e
  simp only [div_pow]
  exact normalized μ _ r (fun g => (A g).trace ^ r) e

end Butson.EightMoment.PeakBridge
end
