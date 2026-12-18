module

public import ConductorDescent.Interval.DigitsClassification

/-!
# A common unit of the exponent alphabet

Divide both exponent rows by a lift of a nonzero grade.
The rescaling transports the exact occurrence tests and
allows the first slot vector to be taken with factor one.
-/

public section

namespace ConductorDescent.Interval.Digits

universe u v

open Boundary Finset
open scoped Classical

variable {G : Type u} [Fintype G] {a b : G → Fin 49} {m : Fin 7 → ℕ}

/-- Divide by the least positive lift of the grade factor. -/
@[expose]
def coefficient (d : Fin 7) : Fin 49 :=
  ![0, 1, 25, 33, 37, 10, 41] d

private theorem recover (d : Fin 7) (ne : d ≠ 0) (i j : Fin 49) :
    coefficient d * i = j ↔ i = join d 0 * j := by
  exact (by decide +kernel :
    ∀ u, u ≠ 0 → ∀ a b, coefficient u * a = b ↔ a = join u 0 * b) d ne i j

private theorem reduce (d : Fin 7) (j : Fin 49) :
    grade (join d 0 * j) = d * grade j := by
  exact (by decide : ∀ u x, grade (join u 0 * x) = u * grade x) d j

private theorem lift_sub (d : Fin 7) (i j : Fin 49) :
    coefficient d * (i - j) = coefficient d * i - coefficient d * j := by
  exact (by decide +kernel :
    ∀ u a b, coefficient u * (a - b) = coefficient u * a - coefficient u * b) d i j

private theorem divide {I : Type u} [Fintype I] {x y : I → Fin 49}
    (h : Uniform x m) {d : Fin 7} (ne : d ≠ 0) (eq : ∀ i, y i = coefficient d * x i) :
    Uniform y (fun k => m (d * k)) := by
  intro j
  have p := h (join d 0 * j)
  simpa only [count, eq, recover _ ne, reduce] using! p

private theorem c0 (d : Fin 7) : coefficient d * 0 = 0 := by
  exact (by decide : ∀ i, coefficient i * 0 = 0) d

theorem Uniform.scale {d v : Fin 7} {p : Triple} (h : Uniform (adjoin a) (counts p (d * v)))
    (ne : d ≠ 0) : Uniform (adjoin (fun x => coefficient d * a x)) (counts p v) := by
  have cancel : ∀ i j : Fin 7, d * i = d * v * j ↔ i = v * j :=
    (by decide +kernel :
      ∀ u, u ≠ 0 → ∀ w i j : Fin 7, u * i = u * w * j ↔ i = w * j) d ne v
  have eq : (fun i => counts p (d * v) (d * i)) = counts p v := by
    have zero : ∀ i : Fin 7, d * i = 0 ↔ i = 0 :=
      (by decide : ∀ u, u ≠ 0 → ∀ i : Fin 7, u * i = 0 ↔ i = 0) d ne
    funext i
    simp only [counts, cancel, zero]
  rw [← eq]
  apply divide h ne
  rintro (_ | x)
  · exact (c0 _).symm
  rfl

variable [Group G]

theorem Admissible.scale (h : Admissible a b) {d : Fin 7} (ne : d ≠ 0) :
    Admissible (fun x => coefficient d * a x) (fun x => coefficient d * b x) := by
  obtain ⟨l, left⟩ := h.1
  obtain ⟨r, right⟩ := h.2.1
  refine ⟨⟨_, divide left ne ?_⟩, ⟨_, divide right ne ?_⟩, fun t ht => ?_⟩
  · rintro (_ | x)
    · exact (c0 _).symm
    rfl
  · rintro (_ | x)
    · exact (c0 _).symm
    rfl
  obtain ⟨m, hm⟩ := h.2.2 t ht
  refine ⟨_, divide hm ne ?_⟩
  rintro ((_ | x) | (_ | x))
  · exact (c0 _).symm
  · exact (lift_sub _ _ _).symm
  · exact (c0 _).symm
  exact (lift_sub _ _ _).symm

end ConductorDescent.Interval.Digits
