module

public import RFT31CubeGrouping
public import RFT31CubeEvaluation
public import RFT31GraphWeights

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Diagonal

open CongruenceTorus.ShortRelation
open scoped Classical

variable {s : ℕ} {ρ x y : ℂ}

theorem sector_add (e f : Packet s) (c : ℂ) :
    sector (add e f) c = sector e c + sector f c := by
  simp [sector, weighted, piece, add, Finset.sum_filter, Finset.sum_disjSum]
  congr 1

theorem sector_scalar (s : ℕ) (a : ℤ) (c : ℂ) :
    sector (scalar s a) c = if (1 : ℂ) = c then (a : ℂ) else 0 := by
  by_cases h : (1 : ℂ) = c
  · subst c
    simp [sector, scalar, singleton, weighted, piece]
  · simp [sector, scalar, singleton, weighted, piece, h]

theorem in_classes (e : Packet s) (i : e.Label) (hi : i ∈ e.support) :
    e.phase i ^ 3 ∈ classes e :=
  Finset.mem_image_of_mem _ hi

theorem sector_sum (e : Packet s) : ∑ t ∈ classes e, sector e t = value e :=
  Finset.sum_fiberwise_of_maps_to (in_classes e) (fun i => (e.coeff i : ℂ) * e.phase i)

theorem phase_order (e : Packet s) (j : e.Label) (hj : j ∈ e.support) :
    IsOfFinOrder (e.phase j) :=
  isOfFinOrder_iff_pow_eq_one.mpr ⟨_, pow_pos (by decide : 0 < 3) _, e.roots j hj⟩

theorem same_cube (e : Packet s) (i j : e.Label) (hj : j ∈ e.support) :
    (e.phase i * (starRingEnd ℂ) (e.phase j)) ^ 3 = 1 ↔
      e.phase j ^ 3 = e.phase i ^ 3 := by
  have hu := phase_order e j hj
  rw [CongruenceTorus.torsion_star hu, ← div_eq_mul_inv, div_pow,
    div_eq_one_iff_eq (pow_ne_zero 3 (CongruenceTorus.torsion_ne hu)), eq_comm]

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Diagonal
