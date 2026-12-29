module

public import Cyc22PlaneCloud

/-! Indicator interpolation for the abstract sign cube, weighted by distinct labels. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

/-- Each coordinate is a sign, not a border zero. -/
abbrev Cube (p : Point) : Prop :=
  (p.first = 1 ∨ p.first = -1) ∧ (p.second = 1 ∨ p.second = -1) ∧
    (p.third = 1 ∨ p.third = -1)

/-- An unnormalized sign-cube selector. -/
@[expose] def weight (e p : Point) : ℤ :=
  (1 + e.first * p.first) * (1 + e.second * p.second) * (1 + e.third * p.third)

/-- The number of labels, not distinct coordinate triples. -/
@[expose] def mass {ι : Type} (s : Finset ι) (v : ι → Point) (e : Point) : ℕ :=
  (s.filter fun i => v i = e).card

theorem one_factor {a b : ℤ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    1 + a * b = if b = a then 2 else 0 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

theorem indicator {e p : Point} (he : Cube e) (hp : Cube p) :
    weight e p = if p = e then 8 else 0 := by
  rw [weight, one_factor he.1 hp.1, one_factor he.2.1 hp.2.1, one_factor he.2.2 hp.2.2]
  by_cases a : p.first = e.first
  · by_cases b : p.second = e.second
    · by_cases c : p.third = e.third
      · have d : p = e := by
          cases p; cases e
          simp only [Point.mk.injEq]
          exact ⟨a, b, c⟩
        rw [ite_eq_left a, ite_eq_left b, ite_eq_left c, ite_eq_left d]; decide
      · have d : p ≠ e := fun h => c (congrArg Point.third h)
        rw [ite_eq_right c, ite_eq_right d, mul_zero]
    · have d : p ≠ e := fun h => b (congrArg Point.second h)
      rw [ite_eq_right b, ite_eq_right d, mul_zero, zero_mul]
  · have d : p ≠ e := fun h => a (congrArg Point.first h)
    rw [ite_eq_right a, ite_eq_right d, zero_mul, zero_mul]

theorem count_weight {ι : Type} {s : Finset ι} {v : ι → Point}
    (inside : ∀ i ∈ s, Cube (v i)) {e : Point} (he : Cube e) :
    (∑ i ∈ s, weight e (v i)) = 8 * (mass s v e : ℤ) := by
  calc
    _ = ∑ i ∈ s, if v i = e then (8 : ℤ) else 0 :=
      Finset.sum_congr rfl fun i hi => indicator he (inside i hi)
    _ = _ := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mass, mul_comm]

theorem inside_cube {a b c x : F} (hx : x ∈ ({a, b, c} : Keys)ᶜ) :
    Cube (viewAt a b c x) := by
  simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  exact ⟨tone_sign (sub_ne_zero.mpr hx.1), tone_sign (sub_ne_zero.mpr hx.2.1),
    tone_sign (sub_ne_zero.mpr hx.2.2)⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane
