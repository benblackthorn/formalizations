module

public import BHT4FrameDerivative
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finrank

public section

/- Four actual Pack entries, not a surjectivity assumption on the
   entire address table. Each read is real-linear on matrix velocities. -/
namespace BHT4Block.Physical

open BHT4Block.Velocity BHP3Rect.Spectrum BHP3Rect.Spectrum.Listed

/-- Chosen diagonal position carrying the specified non-inverted root. -/
noncomputable def probe (b c : Bool) : Pack := Classical.choose (slot_hit b c)

theorem probe_at (b c : Bool) : project (addressOf (probe b c)) = positiveSlot b c :=
  Classical.choose_spec (slot_hit b c)

theorem four_angles : Module.finrank ℝ Angles = 4 := by
  simp only [Angles,Module.finrank_prod,CommSemiring.finrank_self]

namespace Frame

variable {a : Full} (D : Frame a)

/-- Extract one angular speed from the imaginary diagonal in the spectral basis. -/
noncomputable def readAt (b c : Bool) : Space →ₗ[ℝ] ℝ where
  toFun X := (D.box X (probe b c) (probe b c)).im
  map_add' X Y := by
    rw [map_add]
    exact Complex.add_im _ _
  map_smul' r X := by
    rw [map_smul]
    exact Complex.smul_im r _

/-- Read the four independent angular speeds in the two root triples. -/
noncomputable def readFour : Space →ₗ[ℝ] Angles where
  toFun X := ((D.readAt false false X,D.readAt false true X),
              (D.readAt true false X,D.readAt true true X))
  map_add' X Y :=
    Prod.ext (Prod.ext (map_add (D.readAt false false) X Y) (map_add (D.readAt false true) X Y))
      (Prod.ext (map_add (D.readAt true false) X Y) (map_add (D.readAt true true) X Y))
  map_smul' r X :=
    Prod.ext (Prod.ext (map_smul (D.readAt false false) r X) (map_smul (D.readAt false true) r X))
      (Prod.ext (map_smul (D.readAt true false) r X) (map_smul (D.readAt true true) r X))

theorem read_speed (X : Space) (b c : Bool) :
    speed (D.readFour X) (positiveSlot b c) = (D.box X (probe b c) (probe b c)).im := by
  rw [speed_read]
  cases b <;> cases c <;> rfl

theorem read_slice (u : Angles) : D.readFour (slice D.E D.L (frequency u)) = u := by
  have slot (b c : Bool) :
      D.readAt b c (slice D.E D.L (frequency u)) = speed u (positiveSlot b c) := by
    change (D.box (slice D.E D.L (frequency u)) (probe b c) (probe b c)).im = _
    rw [D.box_slice, Matrix.diagonal_apply_eq, frequency, probe_at,
      Complex.mul_I_im, Complex.ofReal_re]
  simp only [speed_read] at slot
  exact Prod.ext (Prod.ext (slot false false) (slot false true))
    (Prod.ext (slot true false) (slot true true))

theorem diagonal_velocity {X : Space} (hx : X ∈ germs (cyclic a)) :
    D.box X = Matrix.diagonal (frequency (D.readFour X)) := by
  obtain ⟨q,start,d⟩ := D.diagonal_germ hx
  have four (b c : Bool) :
      Runs (fun t => (pick (positiveSlot b c)).val (q t))
        (speed (D.readFour X) (positiveSlot b c)) := by
    rw [D.read_speed]
    have rate := d (probe b c) (probe b c)
    simp only [Matrix.diagonal_apply_eq,phase,probe_at] at rate
    have one : (pick (positiveSlot b c)).val (q 0) = 1 := by
      rw [start,Torus.Coord.one]
    exact runs_of_deriv one rate
  apply Matrix.ext
  intro i j
  by_cases same : i = j
  · subst j
    have h := d i i
    simp only [Matrix.diagonal_apply_eq] at h
    rw [Matrix.diagonal_apply_eq]
    exact h.unique (all_rates q (D.readFour X) four (project (addressOf i))).2
  · have h := d i j
    simp only [Matrix.diagonal_apply_ne _ same] at h
    rw [Matrix.diagonal_apply_ne _ same]
    have c : HasDerivAt (fun _ : ℝ => (0 : ℂ)) 0 0 := by apply hasDerivAt_const
    exact h.unique c

theorem slice_read {X : Space} (hx : X ∈ germs (cyclic a)) :
    slice D.E D.L (frequency (D.readFour X)) = X := by
  apply D.box_injective
  rw [D.box_slice,D.diagonal_velocity hx]

/-- Recover the four real coordinates of an infinitesimal cyclic action. -/
noncomputable def tangentEquiv : germs (cyclic a) ≃ₗ[ℝ] Angles where
  toFun X := D.readFour X.val
  invFun u := ⟨slice D.E D.L (frequency u),D.tangent_in u⟩
  left_inv X := Subtype.ext (D.slice_read X.property)
  right_inv u := D.read_slice u
  map_add' X Y := map_add D.readFour X.val Y.val
  map_smul' r X := map_smul D.readFour r X.val

include D in
theorem cyclic_finrank : Module.finrank ℝ (germs (cyclic a)) = 4 :=
  D.tangentEquiv.finrank_eq.trans four_angles

end Frame

end BHT4Block.Physical
