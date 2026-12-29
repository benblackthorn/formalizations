module

public import BHP6DitaGauge
public import BHP6DitaGrid

import BHP6DitaExpansion

public section

noncomputable section

namespace BHP6.Dita
open Complex Site
open BHT11Prime.MarkCut
open Skew (Edge assemble)
open scoped ComplexConjugate

/-- Read the four free parameters from the skew part of the real array. -/
@[expose] def extract (Y : Vel) : Fin 4 → ℝ := Skew.choose (decode (oddPart Y))

/-- Reconstruct and dephase the array from four real parameters at phase `c`. -/
@[expose] def put (c : ℂ) (z : Fin 4 → ℝ) : Vel :=
  pin (symGrid c.im z + skewGrid (assemble c.re z))

theorem extract_put (c : ℂ) (z : Fin 4 → ℝ) : extract (put c z) = z := by
  unfold extract put
  rw [odd_pin (grid_polar _ _ _), decode_grid]
  funext j
  fin_cases j <;> rfl

variable {c : ℂ}

theorem tangent_put (hc : c * conj c = 1) (z : Fin 4 → ℝ) : put c z ∈ Tangent c := by
  unfold put
  rw [physical hc (grid_polar _ _ _), tests_iff hc]
  exact ⟨Skew.enters c.re z, imaginary c.re c.im z⟩

theorem determined {p q x : Vel} (hp : Polar p x) (hq : Polar q x)
    (e : ∀ f : Edge, 2*p (ends f).1 (ends f).2 = 2*q (ends f).1 (ends f).2) : p = q := by
  have same (f : Edge) : p (ends f).1 (ends f).2 = q (ends f).1 (ends f).2 :=
    mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) (e f)
  apply Matrix.ext
  intro i j
  by_cases eq : i = j
  · subst j; rw [hp.diag, hq.diag]
  obtain ⟨f, h | h⟩ := orientation i j eq
  · simpa only [h] using same f
  · have swapped : p j i = q j i := by simpa only [h] using same f
    rw [hp.sym i j, hq.sym i j] at swapped
    exact swapped

theorem parts (hc : c * conj c = 1) {Y : Vel} (hy : Y ∈ Tangent c) :
    evenPart Y = symGrid c.im (extract Y) ∧
    oddPart Y = skewGrid (assemble c.re (extract Y)) := by
  obtain ⟨_,hr,hv⟩ := (mem_marked _ o o Y).mp hy
  have h := polarize Y hr hv
  have okay : pin (evenPart Y + oddPart Y) ∈ Tangent c := by rw [unpin Y hr hv]; exact hy
  have edges := (physical hc h).mp okay
  have grids := (tests_iff hc (evenPart Y) (decode (oddPart Y))).mp
    (by rw [grid_decode h]; exact edges)
  have w : assemble c.re (extract Y) = decode (oddPart Y) :=
    Skew.recover c.re _ grids.1
  have ox : oddPart Y = skewGrid (assemble c.re (extract Y)) := by
    rw [w, grid_decode h]
  refine ⟨?_,ox⟩
  have hq : Polar (symGrid c.im (extract Y)) (oddPart Y) := by
    rw [ox]
    exact grid_polar _ _ _
  apply determined h hq
  intro e
  have he := imaginary c.re c.im (extract Y) e
  rw [w] at he
  exact (grids.2 e).trans he.symm

theorem put_extract (hc : c * conj c = 1) {Y : Vel} (hy : Y ∈ Tangent c) :
    put c (extract Y) = Y := by
  obtain ⟨_,hr,hv⟩ := (mem_marked _ o o Y).mp hy
  unfold put
  rw [← (parts hc hy).1, ← (parts hc hy).2]
  exact unpin Y hr hv

end BHP6.Dita
