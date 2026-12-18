module

public import ConductorDescent.Census24.PositiveCorrelations

/-!
# Dilating and reversing the test vector

Multiplying the digits by a unit permutes the group and the
digit classes. For the centered coefficients, reversing time
preserves the first list and negates the second.
-/

public section

namespace ConductorDescent.Pentagon.Positive

open Finset

/-- Either orientation of the time coordinate. -/
@[expose]
def orientation (b : Bool) : Equiv.Perm (ZMod 4) :=
  if b then Equiv.neg _ else Equiv.refl _

/-- The group permutation for one choice of frequency and orientation. -/
@[expose]
def frequency (u : (Digit 5)ˣ) (b : Bool) : Equiv.Perm Plane :=
  (orientation b).prodCongr u.mulLeft

theorem direction_unit {z : ℕ × ℕ} (hz : z ∈ directions) :
    ∃ u : (Digit 5)ˣ, (u : Digit 5) = z.1 := by
  have h : directions.all (fun z => decide (z.1.Coprime 25)) = true := by decide +kernel
  exact (ZMod.isUnit_iff_coprime z.1 25).mpr (of_decide_eq_true (List.all_eq_true.mp h z hz))

variable (u : (Digit 5)ˣ) (b : Bool)

theorem orientation_add (j k : ZMod 4) :
    orientation b (j+k) = orientation b j + orientation b k := by
  cases b
  · rfl
  exact neg_add _ _

theorem frequency_at (j : ZMod 4) (d : Digit 5) :
    frequency u b (j,d) = (orientation b j,(u : Digit 5)*d) := rfl

theorem frequency_add (p q : Plane) :
    frequency u b (p+q) = frequency u b p + frequency u b q := by
  change (orientation b (p.1+q.1),(u : Digit 5)*(p.2+q.2)) = _
  rw [orientation_add, mul_add]
  rfl

theorem frequency_balanced : Balanced (wave ∘ frequency u b) := by
  constructor
  · intro i d
    have h := wave_balanced.1 (orientation b i) ((u : Digit 5)*d)
    rw [← Equiv.sum_comp (orientation b)] at h
    simp only [Function.comp_apply, frequency_at, orientation_add]
    exact h
  intro i d
  have h := wave_balanced.2 (orientation b i) ((u : Digit 5)*d)
  rw [← Equiv.sum_comp u.mulLeft] at h
  simp only [Function.comp_apply, frequency_at, mul_add, mul_left_comm (u : Digit 5) 5]
  exact h

theorem frequency_auto (p : Plane) :
    auto (wave ∘ frequency u b) p = auto wave (frequency u b p) := by
  simp only [auto, Function.comp_apply, frequency_add]
  exact Equiv.sum_comp (frequency u b) fun t => wave (t+frequency u b p)*wave t

theorem frequency_zero : auto (wave ∘ frequency u b) 0 = 3220 := by
  rw [frequency_auto, show frequency u b 0 = 0 by
    rw [show (0 : Plane) = (0,0) from rfl, frequency_at, mul_zero]
    cases b <;> rfl]
  exact wave_at_zero

end ConductorDescent.Pentagon.Positive
