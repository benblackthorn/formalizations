module

public import BHT4AngularReach
public import BHP3DiagonalPrice

public section

/- The four coordinate positions exist separately. No surjectivity
   hypothesis on a spectral address map, no dimension assertion. -/
namespace BHT4Block.Velocity

open BHP3CRT.Cubic.Quintic.Phases BHP3Rect.Spectrum BHP3Rect.Spectrum.Listed
open BHP3Rect (Site)

/-- Non-inverted label for either of the first two roots of a selected triple. -/
@[expose] def positiveSlot (b c : Bool) : Lamps :=
  .inr ((b,false),if c then 1 else 0)

theorem slot_hit (b c : Bool) :
    ∃ j : Pack, project (addressOf j) = positiveSlot b c := by
  let a : Point := .inr (((b,false),if c then 1 else 0),false)
  have pos : weight a ≠ 0 := by
    change (4 : ℕ) ≠ 0
    decide
  by_contra bad
  have miss (j : Pack) : addressOf j ≠ a := by
    intro e
    apply bad
    refine ⟨j,?_⟩
    rw [e]; rfl
  apply pos
  rw [← fiber a]
  exact Finset.sum_eq_zero (fun j _ => ite_eq_right (miss j))

theorem phase_injective : Function.Injective phase := by
  intro p q e
  have atSlot (b c : Bool) :
      (pick (positiveSlot b c)).val p = (pick (positiveSlot b c)).val q := by
    obtain ⟨j,hj⟩ := slot_hit b c
    apply Circle.coe_injective
    have h := congrFun e j
    unfold phase at h
    rw [hj] at h
    exact h
  simp only [pick_read] at atSlot
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · exact atSlot false false
  · exact atSlot false true
  · exact atSlot true false
  · exact atSlot true true

variable {E : Matrix Site Pack ℂ} {L : Matrix Pack Site ℂ}

theorem recover (back : L*E = 1) (v : Pack → ℂ) :
    L * slice E L v * E = Matrix.diagonal v := by
  rw [slice, ← Matrix.mul_assoc L, ← Matrix.mul_assoc L, back, Matrix.one_mul,
    Matrix.mul_assoc _ L E, back, Matrix.mul_one]

theorem slice_injective (back : L*E = 1) : Function.Injective (slice E L) := by
  intro v w h
  have d : Matrix.diagonal v = Matrix.diagonal w := by
    rw [← recover back v, ← recover back w, h]
  funext j
  have e := congrArg (fun M : Matrix Pack Pack ℂ => M j j) d
  simpa only [Matrix.diagonal_apply_eq] using e

theorem faithful (back : L*E = 1) :
    Function.Injective (fun x => slice E L (phase x)) :=
  fun _ _ h => phase_injective (slice_injective back h)

end BHT4Block.Velocity
