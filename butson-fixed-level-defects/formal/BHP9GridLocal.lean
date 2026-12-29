module

public import BHP9GridProbes
public import BHP9GridStripe
public import BHP9ClockGauge
public import BHP9ClockBounds
public import BHT1LiteralGroup
public import Mathlib.Analysis.Calculus.FDeriv.Defs

import BHP9GridPhysical
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

public section

/- A single local differential test, not a uniform lower bound at every
   tensor height. The chart may be any map into the actual joint subgroup. -/
noncomputable section
namespace BHP9.Packing
open scoped Topology
open Butson.SheetMeasure.Physical (Balanced)
open Butson.TensorScale.Literal

variable {G J : Type} [Group G] [Fintype J] [DecidableEq J]

theorem mesh_of_ball (A : G →* Matrix J J ℂ)
    (p : Fin 15 → J × J) (im : Fin 15 → Bool) (φ : Chart → G)
    (c : Chart) {δ : ℝ} (hd : 0 < δ)
    (inside : Metric.ball c δ ⊆ Set.range (fun v => probes p im (A (φ v)))) :
    Mesh (chord A) (15 / δ^2) := by
  classical
  intro n hn
  have grab (i : Grid n) : ∃ v, probes p im (A (φ v)) = tile c δ i :=
    inside (tile_lt c hd hn i)
  let w (i : Grid n) := Classical.choose (grab i)
  have hw (i : Grid n) : probes p im (A (φ (w i))) = tile c δ i := Classical.choose_spec (grab i)
  refine ⟨fun i => φ (w i), ?_⟩
  intro i j
  let x := φ (w i)
  let y := φ (w j)
  have step (k : Fin 15) : (gap (i k) (j k) : ℝ) ≤
      1 / δ^2 * (n : ℝ)^2 * chord A x y := by
    have hk := probe_le p im (A (φ (w i))) (A (φ (w j))) k
    rw [hw i, hw j] at hk
    exact (tiled_gap c hd hn i j k).trans (mul_le_mul_of_nonneg_left hk (by positivity))
  change (steps i j : ℝ) ≤ 15 / δ^2 * (n : ℝ)^2 * chord A x y
  unfold steps
  rw [Nat.cast_sum]
  refine (Finset.sum_le_sum (fun k _ => step k)).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num
  ring

theorem mesh_of_derivative (A : G →* Matrix J J ℂ)
    (p : Fin 15 → J × J) (im : Fin 15 → Bool) (φ : Chart → G)
    (L : Chart →L[ℝ] Chart)
    (h : HasStrictFDerivAt (fun v => probes p im (A (φ v))) L 0)
    (onto : L.range = ⊤) :
    ∃ δ : ℝ, 0 < δ ∧ Mesh (chord A) (15 / δ^2) := by
  have image : Set.range (fun v => probes p im (A (φ v))) ∈
      𝓝 (probes p im (A (φ 0))) := by
    rw [← h.map_nhds_eq_of_surj onto]
    exact Filter.range_mem_map
  obtain ⟨δ,hd,inside⟩ := Metric.mem_nhds_iff.mp image
  exact ⟨δ,hd,mesh_of_ball A p im φ _ hd inside⟩

theorem joint_of_derivative {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {H : Matrix I I ℂ} {ζ : ℂ} (six : Fintype.card I = 6)
    (hz : IsPrimitiveRoot ζ 12) (ht : ∀ i j, H i j ^ 12 = 1) (hb : Balanced H)
    (p : Fin 15 → (I × I) × (I × I)) (im : Fin 15 → Bool)
    (φ : Chart → joint H hz ht hb) (L : Chart →L[ℝ] Chart)
    (h : HasStrictFDerivAt (fun v => probes p im (action H hz ht hb (φ v))) L 0)
    (onto : L.range = ⊤) :
    Clock.Upper (Clock.jointDim H) := by
  obtain ⟨δ,hd,hm⟩ := mesh_of_derivative (action H hz ht hb) p im φ L h onto
  exact physical_upper six hz ht hb (D := 15 / δ^2) (by positivity) hm

end BHP9.Packing
end
