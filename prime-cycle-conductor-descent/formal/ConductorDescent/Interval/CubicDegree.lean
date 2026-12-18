module

public import ConductorDescent.Interval.NineChart

/-!
# Finite differences over the ternary field

The lift calculation uses at most fourteen free first
moments and eight independent second moments. On this
parameter space, degree at most d means that every
difference of order d + 1 vanishes.
-/

public section

namespace ConductorDescent.Interval.Cubic

universe u v

open Nine

/-- Fourteen slots for the first system and eight for second moments. -/
abbrev Params := Fin 22 → F

/-- A translated difference. -/
@[expose]
def delta (f : Params → F) (u x : Params) : F := f (x+u) - f x

/-- Degree bound expressed by iterated differences. -/
@[expose]
def Degree : ℕ → (Params → F) → Prop
  | 0, f => ∀ u x, f (x+u) = f x
  | n+1, f => ∀ u, Degree n (delta f u)

variable {f g : Params → F} {n : ℕ}

theorem Degree.const (n : ℕ) (c : F) : Degree n (fun _ => c) := by
  induction n generalizing c with
  | zero => exact fun _ _ => rfl
  | succ _ ih => exact fun _ => ih (c-c)

theorem Degree.raise (h : Degree n f) : Degree (n+1) f := by
  induction n generalizing f with
  | zero =>
    intro u
    have eq : delta f u = fun _ => 0 := funext fun x => sub_eq_zero.mpr (h u x)
    rw [eq]
    exact const _ _
  | succ _ ih => exact fun u => ih (h u)

theorem Degree.add (a : Degree n f) (b : Degree n g) : Degree n (fun x => f x + g x) := by
  induction n generalizing f g with
  | zero => exact fun u x => congrArg₂ (· + ·) (a u x) (b u x)
  | succ k ih =>
    intro u
    have eq : delta (fun x => f x + g x) u = fun x => delta f u x + delta g u x :=
      funext fun x => by simp only [delta]; ring
    rw [eq]
    exact ih (a u) (b u)

theorem Degree.sub (a : Degree n f) (b : Degree n g) : Degree n (fun x => f x - g x) := by
  induction n generalizing f g with
  | zero => exact fun u x => congrArg₂ (· - ·) (a u x) (b u x)
  | succ k ih =>
    intro u
    have eq : delta (fun x => f x - g x) u = fun x => delta f u x - delta g u x :=
      funext fun x => by simp only [delta]; ring
    rw [eq]
    exact ih (a u) (b u)

theorem Degree.neg (h : Degree n f) : Degree n (fun x => -f x) := by
  simpa only [zero_sub] using (const n 0).sub h

theorem Degree.shift (h : Degree n f) (v : Params) : Degree n (fun x => f (x+v)) := by
  induction n generalizing f with
  | zero =>
    intro u x
    change f (x+u+v) = f (x+v)
    rw [add_right_comm]
    exact h _ _
  | succ k ih =>
    intro u
    have eq : delta (fun x => f (x+v)) u = fun x => delta f u (x+v) :=
      funext fun x => by simp only [delta,add_right_comm x u v]
    rw [eq]
    exact ih (h u)

theorem Degree.scale (h : Degree n f) (c : F) : Degree n (fun x => c * f x) := by
  induction n generalizing f with
  | zero => exact fun u x => congrArg (c * ·) (h u x)
  | succ _ ih =>
    intro u
    have eq : delta (fun x => c * f x) u = fun x => c * delta f u x :=
      funext fun x => (mul_sub _ _ _).symm
    rw [eq]
    exact ih (h u)

theorem Degree.right (h : Degree n f) (c : F) : Degree n (fun x => f x * c) := by
  simpa only [mul_comm c] using h.scale c

end ConductorDescent.Interval.Cubic
