module

public import BHP3WheelActual

public section

/- Move both letters in exactly the same physical Fourier columns.
Pull along T applies the inverse of the active permutation. -/
namespace BHP3Rect.Paired
open Gauss Spectrum Transport

/-- A power of two and a choice among six frequency types. -/
abbrev Wave := Fin 4 × Shell
/-- One central scalar coordinate and two scalar coordinates per power of two. -/
abbrev Solo := Unit ⊕ (Fin 4 × Bool)
/-- Labels of the scalar coordinates and of the three coordinates of each nonzero mode. -/
abbrev Key := Solo ⊕ (Wave × Fin 3)
/-- Coefficients for the 81-dimensional complement of the gauge. -/
abbrev Vec := Key → ℂ

/-- Distinguish special from generic nonzero frequencies. -/
@[expose] def kind : Shell → Bool
  | .inl _ => false
  | .inr _ => true

/-- Frequency representatives `(1,0)` and `(3,1)` for the two local calculations. -/
@[expose] def base (s : Bool) : Plane := if s then (3,1) else (1,0)

/-- Iterate the simultaneous multiplier permutation on row and column indices. -/
def march : ℕ → Site ≃ Site
  | 0 => Equiv.refl Site
  | n+1 => d.trans (march n)

/-- Optionally reflect both residue coordinates. -/
def reflected (i : Bool) : Site ≃ Site := if i then x else Equiv.refl Site
/-- Optionally exchange the axes using the two affine index maps. -/
def exchanged (i : Bool) : Site ≃ Site := if i then y else Equiv.refl Site

/-- Site permutation carrying the representative calculation to the selected frequency. -/
def travel : Wave → Site ≃ Site
  | (k,.inl i) => (reflected i.1).trans ((exchanged i.2).trans (march k.val))
  | (k,.inr i) => (reflected i).trans (march k.val)

private theorem chain {S T : Site ≃ Site} {l m : F}
    (hS : Twists S l) (hT : Twists T m) : Twists (T.trans S) (l*m) := by
  intro a b
  change rect (S (T a)) (S (T b)) = _
  rw [hS, hT, mul_assoc]

theorem march_twist (n : ℕ) : Twists (march n) (2^n) := by
  induction n with
  | zero =>
    intro a b
    rw [pow_zero, one_mul]
    rfl
  | succ n ih =>
    rw [march, pow_succ]
    exact chain ih (show Twists d 2 from d_rect)

theorem travel_twist (w : Wave) : Twists (travel w) (2^w.1.val) := by
  have hr (i : Bool) : Twists (reflected i) 1 := by
    intro a b
    cases i <;> simp [reflected, x_rect]
  have hc (i : Bool) : Twists (exchanged i) 1 := by
    intro a b
    cases i <;> simp [exchanged, y_rect]
  rcases w with ⟨k,i|j⟩
  · simpa only [mul_one] using! chain (chain (march_twist k.val) (hc i.2)) (hr i.1)
  · simpa only [mul_one] using! chain (march_twist k.val) (hr j)

private theorem march_fiber (χ : Phase ℂ) (ν : Plane) (n : ℕ) (f : Tape ℂ) :
    Fiber χ (turn n ν) (pull (march n) f) ↔ Fiber χ ν f := by
  induction n with
  | zero => exact Iff.rfl
  | succ n ih =>
    exact (multiplier_route.fiber (same_W multiplier) χ (turn n ν)
      (pull (march n) f)).trans ih

theorem travel_fiber (χ : Phase ℂ) (w : Wave) (f : Tape ℂ) :
    Fiber χ (address (.inr w)) (pull (travel w) f) ↔
      Fiber χ (base (kind w.2)) f := by
  have hr (i : Bool) (ν : Plane) (g : Tape ℂ) :
      Fiber χ (reflectIf i ν) (pull (reflected i) g) ↔ Fiber χ ν g := by
    cases i
    · exact Iff.rfl
    · exact reflection.fiber (same_W reflect) χ ν g
  have hc (i : Bool) (ν : Plane) (g : Tape ℂ) :
      Fiber χ (crossIf i ν) (pull (exchanged i) g) ↔ Fiber χ ν g := by
    cases i
    · exact Iff.rfl
    · exact crossed.fiber y_W χ ν g
  rcases w with ⟨k,i|j⟩
  · exact (hr i.1 _ _).trans ((hc i.2 _ _).trans (march_fiber χ (1,0) k.val f))
  · exact (hr j _ _).trans (march_fiber χ (3,1) k.val f)

end BHP3Rect.Paired
