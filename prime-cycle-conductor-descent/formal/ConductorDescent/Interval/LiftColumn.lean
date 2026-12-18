module

public import ConductorDescent.Interval.LiftWeight

/-!
# Labels of a weighted column

Only source grades zero and one can contribute. For
a difference of grade one the source must itself have
grade one. The remaining differences need no borrow
in the colour.
-/

public section

namespace ConductorDescent.Interval.Lift

universe u v

open Nine Finset Digits

variable {H : Type v} [CommGroup H] [Fintype H] {σ : H →* Three} (C : Chart σ)
  {A : H → Fin 49 → ℕ} {D : H → Fin 7 → ℕ}

/-- Weighted product at a given starting letter. -/
@[expose]
def letters (A : H → Fin 49 → ℕ) (sq : Bool) (r : Fin 3) (up : Bool)
    (c : Fin 7) (j : Fin 49) : F :=
  pair C sq r (fun y => A y j) (fun y => A y (j - join (level up) c))

private theorem expansion (A : H → Fin 49 → ℕ) (sq : Bool) (r : Fin 3) (up : Bool)
    (c : Fin 7) : columnSum C A sq r up c =
      ∑ i, ∑ u, letters C A sq r up c (join i u) := by
  simp only [columnSum,mass,Nat.cast_sum,sum_mul]
  rw [sum_comm,← Equiv.sum_comp digits,Fintype.sum_prod_type]
  simp only [letters,pair,Nat.cast_sum,sum_mul,digits,Equiv.coe_fn_mk]

theorem binary_sum (h : Binary A D) (sq : Bool) (r : Fin 3) (up : Bool) (c : Fin 7) :
    columnSum C A sq r up c =
      ∑ p, ∑ u, letters C A sq r up c (join (level p) u) := by
  rw [expansion,← sum_subset (subset_univ ({0,1} : Finset (Fin 7)))]
  · rw [sum_pair (by decide : (0 : Fin 7) ≠ 1),Fintype.sum_bool,add_comm]
    rfl
  intro i _ ne
  simp only [mem_insert,mem_singleton,not_or] at ne
  simp only [letters,pair,h.empty _ ne.1 ne.2,zero_mul,sum_const_zero,Nat.cast_zero]

theorem allowed (h : Binary A D) (sq : Bool) (r : Fin 3) (up : Bool)
    (c : Fin 7) (p : Bool) (i : Fin 7) :
    letters C A sq r up c (join (level p) i) =
    if up && !p then 0 else pair C sq r (fun y => A y (join (level p) i))
      (fun y => A y (join (level (p && !up)) (i-c))) := by
  simp only [letters,Moment.subtract]
  split
  · have e : p = false ∧ up = true := by cases p <;> cases up <;> simp_all
    obtain ⟨rfl,rfl⟩ := e
    simp only [pair,h.empty _ (by decide : level false - level true ≠ 0) (by decide),
      mul_zero,sum_const_zero,Nat.cast_zero,zero_mul]
  next e =>
    have b : Moment.borrow (level p) (level up) = 0 ∧
        level p - level up = level (p && !up) := by
      cases p <;> cases up <;> first | decide | contradiction
    rw [b.1,b.2,add_zero]

end ConductorDescent.Interval.Lift
