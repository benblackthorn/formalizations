module

public import ConductorDescent.Applications.Tilting
public import ConductorDescent.Statements.Cycles

/-!
# Both endpoints of a corrected lag

At a correction the two endpoints are the added one. They remain fixed
when the label one has velocity zero.
-/

public section

namespace ConductorDescent

variable {G : Type*} {L : ℕ} {h : ℂ → ℝ}

/-- Tilting fixes the correction at the added row index. -/
theorem tilt_completed (ha : h 1 = 0) (t : ℝ) (W : G → ℂ) :
    completedRow (tiltRow L h t W) = tiltRow L h t (completedRow W) := by
  funext x
  cases x with
  | none =>
    change (1 : ℂ) = tilt L h t 1
    rw [tilt, one_pow, ha, mul_zero, turn_zero, mul_one]
  | some _ => rfl

/-- Both completed rows, with one index for each occurrence. -/
@[expose]
def sites (A B : G → ℂ) : Option G ⊕ Option G → ℂ :=
  Sum.elim (completedRow A) (completedRow B)

/-- Taking both endpoint lists commutes with the tilt. -/
theorem tilt_sites (ha : h 1 = 0) (t : ℝ) (A B : G → ℂ) :
    sites (tiltRow L h t A) (tiltRow L h t B) = tiltRow L h t (sites A B) := by
  rw [sites, tilt_completed ha, tilt_completed ha]
  funext x
  cases x <;> rfl

/-- The two completed rows have only unit entries. -/
theorem sites_unit {A B : G → ℂ} (hA : ∀ i, ‖A i‖ = 1) (hB : ∀ i, ‖B i‖ = 1)
    (x : Option G ⊕ Option G) : ‖sites A B x‖ = 1 := by
  rcases x with ((_ | i) | (_ | j))
  · exact norm_one
  · exact hA i
  · exact norm_one
  · exact hB j

variable [Group G]

/-- Move by the same right lag on both rows, fixing both corrections. -/
@[expose]
def advance (s : G) : Option G ⊕ Option G → Option G ⊕ Option G :=
  Sum.map (Option.map (· * s)) (Option.map (· * s))

/-- Write every corrected occurrence as a product of two endpoints. -/
theorem corrected_product (A B : G → ℂ) (s : G) :
    correctedList A B s = fun x => sites A B x * star (sites A B (advance s x)) := by
  funext x
  rcases x with (_ | i) | (_ | j)
  · exact (show (1 : ℂ) * star 1 = 1 by rw [star_one, one_mul]).symm
  · rfl
  · exact (show (1 : ℂ) * star 1 = 1 by rw [star_one, one_mul]).symm
  · rfl

end ConductorDescent
