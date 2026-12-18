module

public import ConductorDescent.Interval.NineteenCombination

/-!
# An integral bound for the signed circulant

Take the squared length of eight times a combination of spike
columns minus seven times a combination of character columns.
Choosing the second coefficient vector to be the transformed
first gives the required bound without diagonalization.
-/

public section

namespace ConductorDescent.Interval.Nineteen

open Finset
open scoped Classical

universe u

variable {G : Type u} [Fintype G] [Group G] {e f : G → Fin 5} {t s : G} {i j d : Fin 5} {Y : G → ℤ}

/-- Apply the matrix with entries indexed by the relative shift. -/
@[expose]
def action (Y v : G → ℤ) (s : G) : ℤ := ∑ t, v t * Y (s⁻¹*t)

/-- The squared length inequality obtained from the two contrasts. -/
@[expose]
def Bounded (Y : G → ℤ) : Prop := ∀ v, 49 * energy (action Y v) ≤ 320 * energy v

namespace Histograms

variable (h : Histograms e f)
include h

private theorem combined_cross (v : G → ℤ) :
    (∑ p, combine (column e f chi) (action (sign e f) v) p *
      combine (column e f spike) v p) = 140 * energy (action (sign e f) v) := by
  rw [combine_product,energy,mul_sum]
  apply sum_congr rfl
  intro s _
  have at_site : (∑ t, v t * ∑ p, column e f chi s p * column e f spike t p) =
      140 * action (sign e f) v s := by
    rw [action,mul_sum]
    exact sum_congr rfl fun t _ => by rw [h.cross_products,mul_left_comm]
  rw [at_site,sq,mul_left_comm]

theorem bounded : Bounded (sign e f) := by
  intro v
  let w := action (sign e f) v
  have bound := square_bound (combine (column e f chi) w) (combine (column e f spike) v)
  rw [h.combined_cross, orthogonal _ _ 160 h.chi_products,
    orthogonal _ _ 800 h.spike_products] at bound
  unfold w at bound
  omega

end Histograms

end ConductorDescent.Interval.Nineteen
