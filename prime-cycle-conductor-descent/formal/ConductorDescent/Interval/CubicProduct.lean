module

public import ConductorDescent.Interval.CubicDegree

/-!
# Degree bounds for products and finite sums

A difference of a product is a sum of two products.
One factor in each has dropped a degree while the
other has at most been translated.
-/

public section

namespace ConductorDescent.Interval.Cubic

universe u v

open Nine

variable {f g : Params → F} {m n : ℕ}

theorem Degree.mul (a : Degree m f) (b : Degree n g) :
    Degree (m+n) (fun x => f x * g x) := by
  induction m generalizing n f g with
  | zero =>
    have eq : f = fun _ => f 0 := funext fun x => by simpa using a x 0
    rw [eq,zero_add]
    exact b.scale _
  | succ m ih =>
    induction n generalizing g with
    | zero =>
      have eq : g = fun _ => g 0 := funext fun x => by simpa using b x 0
      rw [eq,add_zero]
      exact a.right _
    | succ n inner =>
      intro u
      have eq : delta (fun x => f x * g x) u =
          fun x => delta f u x * g (x+u) + f x * delta g u x :=
        funext fun x => by simp only [delta]; ring
      rw [eq]
      have p := ih (a u) (b.shift u)
      rw [show m + (n+1) = m+1+n by omega] at p
      exact p.add (inner (b u))

theorem Degree.coord (i : Fin 22) : Degree 1 (fun x => x i) := by
  intro u v x
  simp only [delta,Pi.add_apply,add_sub_cancel_left]

theorem Degree.sum {I : Type u} (l : List I) (f : I → Params → F)
    (h : ∀ i, Degree n (f i)) : Degree n (fun x => (l.map (fun i => f i x)).sum) := by
  induction l with
  | nil => exact const n 0
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (h i).add ih

end ConductorDescent.Interval.Cubic
