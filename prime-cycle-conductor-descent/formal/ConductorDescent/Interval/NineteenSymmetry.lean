module

public import ConductorDescent.Interval.NineteenTransfer
import Mathlib.Data.ZMod.Defs

/-!
# A persistent bias is incompatible with reversal

Seven triplings act like a doubling on the order nineteen
time group. Nine doublings then reverse time but multiply
the biased digit by two, contradicting its uniqueness.
-/

public section

namespace ConductorDescent.Interval.Nineteen

open Finset
open scoped Classical

universe u

variable {G : Type u} [Fintype G] [Group G] {e f : G → Fin 5} {t s : G} {i j d : Fin 5}

theorem reverse_tally (e f : G → Fin 5) (t : G) (d : Fin 5) :
    tally e f t⁻¹ (-d) = tally e f t d := by
  have eq (a : G → Fin 5) :
      digitCount (differenceWord a t⁻¹) (-d) = digitCount (differenceWord a t) d := by
    rw [value_count,value_count,← Equiv.sum_comp (Equiv.mulRight t)]
    simp only [Equiv.coe_mulRight,differenceWord,mul_inv_cancel_right,
      ← neg_sub (a _) (a (_ * t)),neg_inj]
    rfl
  rw [tally,tally,eq,eq]

namespace TallyConditions

variable (h : TallyConditions e f)
include h

private theorem persistent (ne : t ≠ 1) (hot : Biased e f t) : Biased e f (t ^ 2) := by
  have chain (n : ℕ) : t ^ (3 ^ n) ≠ 1 ∧ Biased e f (t ^ (3 ^ n)) := by
    induction n with
    | zero => simpa using And.intro ne hot
    | succ n ih =>
      obtain ⟨step,_,bias⟩ := ih
      rw [pow_succ 3, pow_mul]
      exact ⟨(h.low_powers step).2,(h.propagate step bias).1⟩
  have eq : t ^ (3 ^ 7) = t ^ 2 := by
    rw [← pow_mod_orderOf t (3^7),h.order ne,show 3 ^ 7 % 19 = 2 by decide]
  rw [← eq]
  exact (chain 7).2

private theorem impossible (ne : t ≠ 1) (hot : Bias (tally e f t) i) : False := by
  have chain (n : ℕ) :
      t ^ (2 ^ n) ≠ 1 ∧ Bias (tally e f (t ^ (2 ^ n))) (i * 2 ^ n) := by
    induction n with
    | zero => simpa using And.intro ne hot
    | succ n ih =>
      obtain ⟨step,bias⟩ := ih
      rw [pow_succ 2, pow_mul, pow_succ (2 : Fin 5), ← mul_assoc]
      exact ⟨(h.low_powers step).1,(h.propagate step bias).2 (h.persistent step ⟨_,bias⟩)⟩
  have back : t ^ (2 ^ 9) = t⁻¹ := by
    rw [← pow_mod_orderOf t (2^9),h.order ne,show 2 ^ 9 % 19 = 18 by decide]
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ]
    have val := pow_orderOf_eq_one t
    rw [h.order ne] at val
    exact val
  obtain ⟨step,bias⟩ := chain 9
  rw [back] at step bias
  have rev : Bias (tally e f t⁻¹) (-i) :=
    ⟨neg_ne_zero.mpr hot.1,(reverse_tally e f t i).trans hot.2⟩
  have mismatch : ∀ i : Fin 5, i ≠ 0 → i * 2 ^ 9 ≠ -i := by decide
  exact mismatch i hot.1 ((h.profile step).unique bias rev)

theorem even (ne : t ≠ 1) : EvenBins (tally e f t) :=
  (h.profile ne).group.resolve_right (fun ⟨_,hot⟩ => h.impossible ne hot)

end TallyConditions

theorem Histograms.even (h : Histograms e f) (ne : t ≠ 1) : EvenBins (tally e f t) :=
  h.conditions.even ne

end ConductorDescent.Interval.Nineteen
