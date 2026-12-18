module

public import ConductorDescent.Interval.NineColumns

/-!
# Limiting the number of hits from small fibres

For each source fibre the count at a single lag is bounded
by both endpoint populations. The same bound with six-site
sources omitted detects the presence of a large source.
-/

public section

namespace ConductorDescent.Interval.Band

universe u v

open Boundary Finset
open scoped Classical

variable {G : Type u} [Group G] {π : G →* Nine.Three} {S T : Finset G} {t : G}

/-- Upper bound for a single source fibre at a specified lag. -/
@[expose]
def cap (omitSix : Bool) (a b : ℕ) : ℕ :=
  if omitSix ∧ a = 6 then 0 else min a b

/-- Upper bound for all sources above a quotient lag. -/
@[expose]
def limit (omitSix : Bool) (a b : Nine.Triple) : ℕ :=
  cap omitSix a.1 b.1 + cap omitSix a.2.1 b.2.1 + cap omitSix a.2.2 b.2.2

/-- A hit from a source fibre containing six points. -/
@[expose]
def Big (π : G →* Nine.Three) (S T : Finset G) (t : G) : Prop :=
  ∃ x ∈ S, x * t ∈ T ∧ population π S (π x) = 6

private theorem bin (π : G →* Nine.Three) (S T : Finset G) (t : G) (y : Nine.Three)
    {drop : Bool} (omitHit : drop = true → ¬ Big π S T t) :
    population π (S.filter fun x => x*t ∈ T) y ≤
      cap drop (population π S y) (population π T (y * π t)) := by
  have pop (U : Finset G) (z : Nine.Three) :
      population π U z = (U.filter fun x => π x = z).card := by unfold population; congr 2
  rw [pop]
  unfold cap
  split
  next h =>
    apply Nat.le_zero.mpr
    apply card_eq_zero.mpr
    refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
    obtain ⟨e,q⟩ := mem_filter.mp hx
    exact omitHit h.1 ⟨x,(mem_filter.mp e).1,(mem_filter.mp e).2,q ▸ h.2⟩
  rw [pop, pop]
  refine le_min (card_le_card (filter_subset_filter _ (filter_subset _ _))) ?_
  apply card_le_card_of_injOn (· * t)
  · intro x hx
    obtain ⟨e,q⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨(mem_filter.mp e).2, by rw [map_mul, q]⟩
  exact fun _ _ _ _ e => mul_right_cancel e

theorem bound {drop : Bool} (omitHit : drop = true → ¬ Big π S T t)
    {j : Fin 3} (pos : π t = Multiplicative.ofAdd j) :
    cuts S T t ≤ limit drop (Nine.table π S 0) (Nine.table π T j) := by
  rw [cuts, ← sum_population π, Nine.three_sum]
  have all (y) := bin π S T t y omitHit
  simp only [pos] at all
  exact Nat.add_le_add (Nat.add_le_add (all 1) (all (Multiplicative.ofAdd 1)))
    (all (Multiplicative.ofAdd 2))

end ConductorDescent.Interval.Band
