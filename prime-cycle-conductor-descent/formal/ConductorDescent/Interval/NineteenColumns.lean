module

public import ConductorDescent.Interval.NineteenContrasts

/-!
# Integer columns for corrected translates

A column lists both translated words with one correction apiece,
then evaluates a contrast after each of the five digit shifts.
Its inner product with another column reads the lag histogram.
-/

public section

namespace ConductorDescent.Interval.Nineteen

open Finset
open scoped Classical

universe u

variable {G : Type u} [Fintype G] [Group G] {e f : G → Fin 5} {t s : G} {i j d : Fin 5}
  {a b : Fin 5 → ℤ}

/-- One observed or correcting site, together with a digit shift. -/
abbrev Cell (G : Type u) := (Option G ⊕ Option G) × Fin 5

/-- A translated word with the two corrections kept fixed. -/
@[expose]
def translated (e f : G → Fin 5) (t : G) : Option G ⊕ Option G → Fin 5 :=
  Sum.elim (fun x => x.elim 0 (fun y => e (y*t))) (fun x => x.elim 0 (fun y => f (y*t)))

/-- The contrast column at a given translate. -/
@[expose]
def column (e f : G → Fin 5) (a : Fin 5 → ℤ) (t : G) (p : Cell G) : ℤ :=
  a (translated e f t p.1 + p.2)

private theorem corr_at (a b : Fin 5 → ℤ) (i j : Fin 5) :
    ∑ x, a (i+x) * b (j+x) = corr a b (i-j) := by
  rw [corr,← Equiv.sum_comp (Equiv.addLeft j) (fun x => a (i-j+x) * b x)]
  simp only [Equiv.coe_addLeft,← add_assoc,sub_add_cancel]

private theorem shift_count (e : G → Fin 5) (a : Fin 5 → ℤ) (s t : G) :
    ∑ x, a (e (x*s) - e (x*t)) = ∑ x, a (differenceWord e (s⁻¹*t) x) := by
  rw [← Equiv.sum_comp (Equiv.mulRight s) (fun x => a (differenceWord e (s⁻¹*t) x))]
  simp only [differenceWord,Equiv.coe_mulRight,← mul_assoc,mul_inv_cancel_right]

theorem column_product (e f : G → Fin 5) (a b : Fin 5 → ℤ) (s t : G) :
    ∑ p, column e f a s p * column e f b t p =
      pooled e f (s⁻¹*t) (corr a b) := by
  rw [Fintype.sum_prod_type]
  simp only [column,corr_at,Fintype.sum_sum_type,Fintype.sum_option,translated,
    Sum.elim_inl,Sum.elim_inr,Option.elim_none,Option.elim_some,sub_self,shift_count]
  rw [pooled,← show (∑ d, tally e f (s⁻¹*t) d • corr a b d) =
    (∑ d, (tally e f (s⁻¹*t) d : ℤ) * corr a b d) from by simp only [nsmul_eq_mul]]
  rw [tally_sum]
  omega

namespace Histograms

variable (h : Histograms e f)
include h

theorem chi_products (s t : G) :
    (∑ p, column e f chi s p * column e f chi t p) = if s = t then 160 else 0 := by
  rw [column_product, funext chi_chi,h.pooled_spike,inv_mul_eq_one]

theorem spike_products (s t : G) :
    (∑ p, column e f spike s p * column e f spike t p) = if s = t then 800 else 0 := by
  rw [column_product, funext spike_spike,pooled_mul,h.pooled_spike,inv_mul_eq_one]
  split <;> decide

theorem cross_products (s t : G) :
    (∑ p, column e f chi s p * column e f spike t p) = 140 * sign e f (s⁻¹*t) := by
  rw [column_product, funext chi_spike,pooled_mul,h.pooled_chi,← mul_assoc]
  rfl

end Histograms

end ConductorDescent.Interval.Nineteen
