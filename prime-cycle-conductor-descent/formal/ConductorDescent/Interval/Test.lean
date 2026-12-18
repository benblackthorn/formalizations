module

public import ConductorDescent.Interval.Weights
import ConductorDescent.Boundary.Roots

/-!
# The height test preserves sums and pooled right lags

Rephasing multiplies each product by the difference power. Both added products
have difference zero. The test cancels their corrected list difference by
difference, while the identity lag is unchanged term by term.
-/

public section

namespace ConductorDescent

open Boundary

universe u

namespace Interval

variable {G : Type u} [Group G]

/-- The change at one product, with the order of the two sites fixed. -/
theorem weighted_product {z : ℂ} (hz : ‖z‖ = 1) (a b : ℂ) (j k : ℤ) :
    a * z ^ j * star (b * z ^ k) = a * star b * z ^ (j - k) := by
  have nz : z ≠ 0 := by intro eq; simp [eq] at hz
  have hs : star z = z⁻¹ := (Complex.inv_eq_conj hz).symm
  rw [star_mul, star_zpow₀, hs, inv_zpow, zpow_sub₀ nz, div_eq_mul_inv]
  ac_rfl

/-- Each correction contributes one at height difference zero. -/
theorem corrected_rephase (P : OrderedRows G) (U : SiteHeights G) (t : G)
    {z : ℂ} (hz : ‖z‖ = 1) (i : Option G ⊕ Option G) :
    correctedList (rephase P U z).1 (rephase P U z).2 t i =
      correctedList P.1 P.2 t i * z ^ heightDifference U t i := by
  rcases i with (_ | x) | (_ | x)
  · exact (by simp : (1 : ℂ) = 1 * z ^ (0 : ℤ))
  · exact weighted_product hz _ _ _ _
  · exact (by simp : (1 : ℂ) = 1 * z ^ (0 : ℤ))
  · exact weighted_product hz _ _ _ _

/-- Each corrected product is a letter of the starting alphabet. -/
theorem corrected_row {p : ℕ} {P : OrderedRows G} (hA : IsRow p P.1) (hB : IsRow p P.2)
    (t : G) : IsRow p (correctedList P.1 P.2 t) := by
  rintro ((_ | x) | (_ | x))
  · exact one_pow p
  · exact letter_product_star (hA x) (hA (x * t))
  · exact one_pow p
  · exact letter_product_star (hB x) (hB (x * t))

variable [Fintype G]

/-- On the identity lag each height difference vanishes. -/
theorem lag_one (A : G → ℂ) (u : G → ℤ) {z : ℂ} (hz : ‖z‖ = 1) :
    autocorrelation (fun x => A x * z ^ u x) 1 = autocorrelation A 1 := by
  apply Finset.sum_congr rfl
  intro x _
  simpa only [mul_one, sub_self, zpow_zero] using weighted_product hz (A x) (A x) (u x) (u x)

/-- Removing both corrections recovers the pooled right lag. -/
theorem corrected_sum (A B : G → ℂ) (t : G) :
    ∑ i, correctedList A B t i = 2 + (autocorrelation A t + autocorrelation B t) := by
  rw [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option]
  change (1 + autocorrelation A t) + (1 + autocorrelation B t) = _
  rw [add_add_add_comm, one_add_one_eq_two]

/-- Forget the restriction on the two triples without changing any counts. -/
theorem forget_rule {p : ℕ} {P : OrderedRows G} {U : SiteHeights G}
    {rule : (Fin 3 → ℤ) → (Fin 3 → ℤ) → Prop}
    (h : (P, U) ∈ testedAssignments p G rule) :
    (P, U) ∈ testedAssignments p G (fun _ _ => True) := by
  obtain ⟨a, b, ha, hb, _⟩ := h.2.1
  exact ⟨h.1, ⟨a, b, ha, hb, trivial⟩, h.2.2⟩

end Interval

open ConductorDescent.Interval

/-- A successful assignment preserves both sums and all pooled lags on the unit circle. -/
theorem circle_test :
  ∀ (p : ℕ) (G : Type u) [Group G] [Fintype G],
    1 < p → Fintype.card G = 4 * p - 1 →
    ∀ (P : OrderedRows G) (U : SiteHeights G),
    (P, U) ∈ testedAssignments p G (fun _ _ => True) →
      PreservesPooledLags P U ∧ ∀ z : ℂ, ‖z‖ = 1 →
        rowSum (rephase P U z).1 = rowSum P.1 ∧ rowSum (rephase P U z).2 = rowSum P.2 := by
  rintro p G _ _ lo _ P U ⟨⟨⟨hA, hB, lags⟩, s, t⟩, ⟨a, b, ha, hb, _⟩, balance⟩
  constructor
  · intro z hz x
    by_cases hx : x = 1
    · subst x
      exact congrArg₂ (· + ·) (lag_one P.1 U.1 hz) (lag_one P.2 U.2 hz)
    have row := corrected_row (P := P) hA hB x
    have total := weighted_sum lo row (heightDifference U x) (balance x hx) z
    simp only [← corrected_rephase P U x hz, corrected_sum] at total
    rw [lags x hx]
    exact eq_neg_of_add_eq_zero_right total
  · exact fun z _ => ⟨(cycle_sum lo ha z).trans s.symm,
      (cycle_sum lo hb z).trans t.symm⟩

end ConductorDescent
