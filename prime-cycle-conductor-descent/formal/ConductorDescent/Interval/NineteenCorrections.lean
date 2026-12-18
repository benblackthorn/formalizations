module

public import ConductorDescent.Interval.NineteenShort
public import ConductorDescent.Interval.NineteenBalance

/-!
# Two corrections force a nonnegative weight

In a seven-cycle a single hit at one yields seven hits under
seventh powers. A pentagon can absorb only one correction. At
a mixed lag, therefore, at least eight entries become one.
-/

public section

namespace ConductorDescent.Interval.Nineteen

open Boundary Finset SmallNorm Strict Time
open scoped Classical

universe u

variable {k p q r s m : ℕ} {G : Type u} [Fintype G] [Group G] {A B : G → ℂ}
  {V : Quartet k A} {W : Quartet k B} {X Y : Multiset ℂ}
  {L : List ℕ} {t : G} {z w : ℂ} {D S T U : Finset ℂ}
  {H : Display k A B}

private theorem corrected_hits (hk : 0 < k) (pack : Packing k X L)
    (short : ∀ p ∈ L, p = 5 ∨ p = 7) :
    7 * powerCount 1 1 X ≤ powerCount 7 1 X + 6 * L.count 5 := by
  induction pack with
  | nil => simp [powerCount]
  | @cons p a Y L pp pd ha tail ih =>
    have low := ih (fun r h => short r (List.mem_cons_of_mem _ h))
    rw [powerCount_add,powerCount_add,List.count_cons]
    rcases short p (by simp) with rfl | rfl
    · rw [count_coprime hk ha pp (by decide), count_coprime hk ha pp (by decide),
        one_pow,pow_one, pow_right_comm a 7 5]
      by_cases eq : 1 = a ^ 5
      · rw [← eq,one_pow]
        norm_num
        omega
      rw [ite_eq_right eq]
      norm_num
      omega
    rw [count_coprime hk ha pp (by decide), count_full pp (by decide),one_pow,pow_one]
    by_cases eq : 1 = a ^ 7
    · rw [ite_eq_left eq, ite_eq_left eq.symm]
      norm_num
      omega
    rw [ite_eq_right eq, ite_eq_right (Ne.symm eq)]
    norm_num
    omega

namespace Display

variable (H : Display k A B)
include H

theorem hits (pack : Packing k (rowBag (correctedList A B t)) L) (one : L.count 5 = 1) :
    8 ≤ powerCount 7 1 (rowBag (correctedList A B t)) := by
  have := corrected_hits H.pair.odd.pos pack (H.short_primes pack)
  rw [corrected_count 1] at this
  omega

theorem charge (ne : t ≠ 1) :
    powerCount 35 1 (rowBag (correctedList A B t)) ≤
      5 * powerCount 7 1 (rowBag (correctedList A B t)) := by
  obtain ⟨L,pack⟩ := H.pair.lag ne
  rcases H.short_forms pack with pure | mixed
  · simpa only [one_pow] using (balanced H.pair.odd.pos pack pure.1 1).ge
  have low := H.hits pack mixed.1
  have high := powerCount_le 35 1 (rowBag (correctedList A B t))
  rw [corrected_length,H.pair.size] at high
  omega

end Display

end ConductorDescent.Interval.Nineteen
