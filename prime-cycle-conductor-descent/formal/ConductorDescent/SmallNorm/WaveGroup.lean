module

public import ConductorDescent.SmallNorm.WaveChain
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Coordinates on the two halves

An element of order five and an involution suffice to enumerate
the two cosets. Unless every outer element is an involution, one
has order ten and hence the chosen generators commute.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Wave

open Finset

universe u

variable {G : Type u} [Group G] [Fintype G] {g t : G} {s : G → Bool}

/-- Representatives for the two orbits of the subgroup of order five. -/
structure Coordinates (s : G → Bool) (g t : G) : Prop where
  size : Fintype.card G = 10
  sides : Sides s
  five : orderOf g = 5
  two : orderOf t = 2
  inside : s g = true
  outside : s t ≠ true

theorem coordinates (size : Fintype.card G = 10) (sides : Sides s) :
    ∃ g t : G, Coordinates s g t := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  obtain ⟨g, five⟩ := exists_prime_orderOf_dvd_card (G := G) 5 (by rw [size]; decide)
  obtain ⟨t, two⟩ := exists_prime_orderOf_dvd_card (G := G) 2 (by rw [size]; decide)
  refine ⟨g, t, size, sides, five, two, ?_, ?_⟩
  · by_contra out
    have := sides.outer_order size out
    omega
  intro inside
  have := sides.order inside (by intro e; simp [e] at two)
  omega

theorem Coordinates.directions (r : Coordinates s g t) :
    Step g t ∨ ∀ y, s y ≠ true → y⁻¹ = y := by
  by_cases comm : Commute t g
  · exact .inl ⟨r.five, r.two, comm⟩
  right
  intro y hy
  rcases r.sides.outer_order r.size hy with a | b
  · apply inv_eq_of_mul_eq_one_right
    rw [← sq, ← a, pow_orderOf_eq_one]
  have : IsCyclic G := isCyclic_of_orderOf_eq_card y (by
    rw [Nat.card_eq_fintype_card, r.size, b])
  exact (comm (@mul_comm G IsCyclic.commGroup.toCommMagma t g)).elim

theorem Coordinates.inner (r : Coordinates s g t) (n : ℕ) : s (g ^ n) = true := by
  simpa [r.sides.one] using r.sides.orbit r.inside 1 n

theorem Coordinates.outer (r : Coordinates s g t) (n : ℕ) : s (g ^ n * t) ≠ true :=
  fun h => r.outside ((r.sides.same _ _).mp ((r.inner n).trans h.symm))

theorem Coordinates.sum (r : Coordinates s g t) (f : G → ℂ) :
    (∑ x, f x) =
      (f 1 + f g + f (g ^ 2) + f (g ^ 3) + f (g ^ 4)) +
      (f t + f (g * t) + f (g ^ 2 * t) + f (g ^ 3 * t) + f (g ^ 4 * t)) := by
  let p (i : Fin 5) := g ^ i.val
  let u : Fin 5 ⊕ Fin 5 → G := Sum.elim p (fun i => p i * t)
  have inj : Function.Injective p := by
    intro i j e
    exact Fin.ext (pow_injOn_Iio_orderOf (x := g)
      (by rw [r.five]; exact i.isLt) (by rw [r.five]; exact j.isLt) e)
  have disjoint (i j : Fin 5) : p i ≠ p j * t :=
    fun e => r.outer j.val (e ▸ (show s (p i) = true from r.inner i.val))
  have bij : Function.Bijective u := by
    apply (Fintype.bijective_iff_injective_and_card u).mpr
    refine ⟨?_, by simp [r.size]⟩
    rintro (i | i) (j | j) e
    · exact congrArg Sum.inl (inj e)
    · exact (disjoint _ _ e).elim
    · exact (disjoint _ _ e.symm).elim
    exact congrArg Sum.inr (inj (mul_right_cancel e))
  rw [← Equiv.sum_comp (Equiv.ofBijective u bij) f, Fintype.sum_sum_type]
  simp [Equiv.ofBijective_apply, u, p, Fin.sum_univ_succ]
  ring

end ConductorDescent.SmallNorm.Time.Ten.Wave
