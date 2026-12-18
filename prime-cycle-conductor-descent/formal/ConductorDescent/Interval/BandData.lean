module

public import ConductorDescent.Interval.ThirdSpecial

/-!
# The directed column between grades one and minus one

Only the two directed rectangles contribute to grade
difference two. The lag of the first row accounts for
the sign convention of the second row.
-/

public section

namespace ConductorDescent.Interval.Band

universe u v

open Boundary Finset
open scoped Classical

open Digits

/-- The two opposite grades, with one duplicated in the second row. -/
@[expose]
def shape : Shape := ((0,1,6), (1,1,6))

theorem first_valid : Third.Valid shape.1 := by decide

theorem second_valid : Third.Valid shape.2 := by decide

theorem binary : Third.Binary shape := by
  unfold Third.Binary Only
  decide +kernel

variable {G : Type u} [Group G] [Fintype G] {a b : G → Fin 49}
  {ε : Bool} {π : G →* Nine.Three}

/-- Sources of the grade-two differences. -/
@[expose]
def source (a : G → Fin 49) := sites (grade ∘ a) 1

/-- Targets of the grade-two differences. -/
@[expose]
def target (a : G → Fin 49) := sites (grade ∘ a) 6

private theorem one_pair {m : Fin 7 → ℕ} (h : Uniform (adjoin a) m)
    (only : Only 1 m) (t : G) :
    column (grade ∘ a) t 2 = cuts (source a) (target a) t := by
  rw [column, cuts_from, source, sites, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  have step : ∀ i j : Fin 7, (i = 0 ∨ i = 1 ∨ i = -1) → (j = 0 ∨ j = 1 ∨ j = -1) →
      (if i - j = 2 then 1 else 0 : ℕ) = if i = 1 then (if j = 6 then 1 else 0) else 0 :=
    by decide +kernel
  simp only [target, sites, mem_filter, mem_univ, true_and]
  exact step _ _ (only _ (h.used x)) (only _ (h.used (x*t)))

/-- Count at lag t in the convention of the second row. -/
@[expose]
noncomputable def hits (a b : G → Fin 49) (ε : Bool) (t : G) : ℕ :=
  cuts (source a) (target a) (turn ε t) + cuts (source b) (target b) t

omit [Fintype G] in
theorem twist (ε : Bool) (π : G →* Nine.Three) (t : G) :
    π (turn ε t) = view π ε t := by cases ε <;> simp [view, turn]

theorem multiple (h : Oriented a b shape ε) (t : G) : 7 ∣ hits a b ε t := by
  have dv := h.divides (by decide : (2 : Fin 7) ≠ 0) (turn ε t)
  have back : turn ε (turn ε t) = t := by cases ε <;> simp [turn]
  rwa [back, one_pair h.left binary.1, one_pair h.right binary.2] at dv

theorem total (h : Oriented a b shape ε) (π : G →* Nine.Three) (u : Nine.Three) :
    (∑ t with view π ε t = u, hits a b ε t) =
      mass (table π (grade ∘ a)) u 2 + mass (table (view π ε) (grade ∘ b)) u 2 := by
  simp only [hits, sum_add_distrib, ← one_pair h.left binary.1, ← one_pair h.right binary.2]
  have eq (ρ : G →* Nine.Three) (f : G → Fin 49) :
      (∑ t with ρ t = u, column (grade ∘ f) t 2) = mass (table ρ (grade ∘ f)) u 2 := by
    refine Eq.trans ?_ (fibre_mass ρ _ u _)
    congr 2
  rw [eq, ← eq π]
  congr 1
  exact sum_equiv (turn ε) (fun t => by simp [twist]) (fun _ _ => rfl)

end ConductorDescent.Interval.Band
