module

public import RFT31CubeClauses
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Diagonal

open CongruenceTorus.ShortRelation
open scoped Classical

variable {s : ℕ} {ρ x y : ℂ}

/-- Weighted phase product restricted to pairs with a cube-root phase ratio. -/
noncomputable abbrev term (e : Packet s) (i j : e.Label) : ℂ :=
  if (e.phase i * (starRingEnd ℂ) (e.phase j)) ^ 3 = 1 then
    ((e.coeff i * e.coeff j : ℤ) : ℂ) * (e.phase i * (starRingEnd ℂ) (e.phase j))
  else 0

theorem right_class (e : Packet s) (i : e.Label) {c : ℂ} (hi : e.phase i ^ 3 = c) :
    ∑ j ∈ e.support, term e i j =
      ((e.coeff i : ℂ) * e.phase i) * (starRingEnd ℂ) (sector e c) := by
  rw [sector, weighted, map_sum, Finset.mul_sum, piece, Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro j hj
  simp only [term, same_cube e i j hj, hi]
  split
  · rw [Int.cast_mul, map_mul, map_intCast]
    ring
  · rfl

theorem unit_sector (e : Packet s) : sector (square e) 1 = fee e := by
  change (∑ p ∈ (e.support ×ˢ e.support).filter (fun p =>
    (e.phase p.1 * (starRingEnd ℂ) (e.phase p.2)) ^ 3 = 1),
      ((e.coeff p.1 * e.coeff p.2 : ℤ) : ℂ) *
      (e.phase p.1 * (starRingEnd ℂ) (e.phase p.2))) = _
  rw [Finset.sum_filter, Finset.sum_product]
  change (∑ i ∈ e.support, ∑ j ∈ e.support, term e i j) = _
  rw [← Finset.sum_fiberwise_of_maps_to (in_classes e)]
  refine Finset.sum_congr rfl ?_
  intro c _
  change (∑ i ∈ piece e.support e.phase 3 c, ∑ j ∈ e.support, term e i j) =
    sector e c * (starRingEnd ℂ) (sector e c)
  have hh : sector e c * (starRingEnd ℂ) (sector e c) =
      ∑ i ∈ piece e.support e.phase 3 c,
        ((e.coeff i : ℂ) * e.phase i) * (starRingEnd ℂ) (sector e c) :=
    Finset.sum_mul _ _ _
  rw [hh]
  exact Finset.sum_congr rfl fun i hi => right_class e i (Finset.mem_filter.mp hi).2

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Diagonal
