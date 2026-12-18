module

public import ConductorDescent.Interval.NineteenTallies
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Defs

/-!
# A numerical profile at one nonidentity lag

The total number of terms and the product of all of them impose
two further restrictions. The latter follows by telescoping
the digit differences.
-/

public section

namespace ConductorDescent.Interval.Nineteen

open Finset
open scoped Classical

universe u

variable {G : Type u} [Fintype G] [Group G] {e f : G → Fin 5} {t s : G} {i j d : Fin 5}

/-- Numerical conditions on the five bins, including the congruences. -/
structure Profile (n : Fin 5 → ℕ) : Prop where
  zero : n 0 = 6
  parts : ∀ d, d ≠ 0 → n d % 7 = 1
  total : n 1 + n 2 + n 3 + n 4 = 32
  residue : (n 1 + 2 * n 2 + 3 * n 3 + 4 * n 4) % 5 = 0

private theorem telescope (e : G → Fin 5) (t : G) :
    ∑ x, differenceWord e t x = 0 := by
  simp only [differenceWord,sum_sub_distrib]
  exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.mulRight t) e).symm

open scoped Fin.CommRing in
private theorem weighted (e f : G → Fin 5) (t : G) :
    (∑ d : Fin 5, tally e f t d * d.val) % 5 = 0 := by
  have eq : ∑ d, tally e f t d • d = (0 : Fin 5) := by
    rw [tally_sum e f t (fun d => d),telescope,telescope,add_zero]
  have cast : (↑(∑ d : Fin 5, tally e f t d * d.val : ℕ) : Fin 5) = 0 := by
    simpa only [Nat.cast_sum,Nat.cast_mul,Fin.cast_val_eq_self,nsmul_eq_mul] using eq
  simpa only [Fin.val_natCast, Fin.val_zero] using congrArg Fin.val cast

theorem TallyConditions.profile (h : TallyConditions e f) (ne : t ≠ 1) :
    Profile (tally e f t) := by
  refine ⟨h.zero t ne,h.other t ne,?_,?_⟩
  · have all := tally_sum e f t (fun _ => (1 : ℕ))
    simp only [Fin.sum_univ_five,smul_eq_mul,mul_one,sum_const,card_univ,h.size,h.zero t ne] at all
    omega
  have law := weighted e f t
  rw [Fin.sum_univ_five] at law
  norm_num at law
  omega

end ConductorDescent.Interval.Nineteen
