module

public import BHP3GridStitch

public section

/- Read an arbitrary ordered block of the proposed operator by
an input supported in one source cell. -/
namespace BHP3Rect.Paired
open Spectrum

/-- Coordinate vector supported on one selected scalar entry. -/
noncomputable def point (j : Solo) : Vec
  | .inl i => if i = j then 1 else 0
  | .inr _ => 0

/-- Embed a three-vector at a single nonzero frequency. -/
noncomputable def ray (j : Wave) (x : Fin 3 → ℂ) : Vec
  | .inl _ => 0
  | .inr (i,k) => if i = j then x k else 0

variable (d : StripeArray) (H : LaneArray)

theorem read_point (i j : Solo) : stitch d H (point j) (.inl i) = d i j := by
  rw [stitch_solo, Finset.sum_eq_single j]
  · simp [point]
  · intro k _ hk
    simp [point,hk]
  · simp

theorem read_ray (i j : Wave) (x : Fin 3 → ℂ) :
    colAt (stitch d H (ray j x)) i = (H i j).mulVec x := by
  rw [stitch_col, Finset.sum_eq_single j]
  · have h : colAt (ray j x) j = x := by funext k; simp [colAt,ray]
    rw [h]
  · intro w _ hw
    have h : colAt (ray j x) w = 0 := by funext k; simp [colAt,ray,hw]
    rw [h,Matrix.mulVec_zero]
  · simp

theorem stitch_eq (e : StripeArray) (G : LaneArray) :
    stitch d H = stitch e G ↔ (∀ i j, d i j = e i j) ∧ ∀ i j, H i j = G i j := by
  constructor
  · intro h
    constructor
    · intro i j
      rw [← read_point d H i j, ← read_point e G i j, h]
    · intro i j
      apply by_action
      intro x
      rw [← read_ray d H i j x, ← read_ray e G i j x, h]
  · rintro ⟨h,k⟩
    rw [show d = e from funext (fun i => funext (h i)),
      show H = G from funext (fun i => funext (k i))]

end BHP3Rect.Paired
