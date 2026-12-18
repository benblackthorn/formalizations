module

public import ConductorDescent.Applications.BandSpectrum
public import ConductorDescent.Applications.DifferenceCounts
import ConductorDescent.Applications.CoverSymmetry

/-!
# The projection modulo three

The two interior levels at span three appear alone in their
residue classes. The endpoints coalesce, so one directed
profile on the two interior masks suffices.
-/

public section

namespace ConductorDescent.NineMotion

open Motion Crossings HeightFactors Finset

/-- Two overlaps and one directed product, centred at lag zero. -/
@[expose]
def profile (S T : Finset (ZMod 29)) (d : ZMod 29) : ZMod 5 :=
  (differenceCount S S d : ZMod 5) + differenceCount T T d + differenceCount S T d -
    S.card - T.card

/-- A height class for the reduction modulo three. -/
def third (U : Heights) (a : ℤ) (r : ZMod 3) : Finset (ZMod 29) :=
  univ.filter fun i => ((U (Multiplicative.ofAdd i) - a : ℤ) : ZMod 3) = r

private def markAt (i j : ZMod 3) : ZMod 5 := if i = j then 1 else 0

private def digit (i : ZMod 3) : ZMod 5 := markAt i 1 + 3 * markAt i 2

private def offset (i : ZMod 3) : ZMod 5 := 3 * markAt i 1 + markAt i 2

private theorem local_identity : ∀ i j : ZMod 3,
    markAt i 1 * markAt j 1 + markAt i 2 * markAt j 2 +
      markAt i 1 * markAt j 2 - markAt i 1 - markAt i 2 =
        digit (i - j) + offset i - offset j := by decide

private theorem expand (S T : Finset (ZMod 29)) (d : ZMod 29) :
    (differenceCount S T d : ZMod 5) =
      ∑ i, (if i ∈ S then 1 else 0) * (if i - d ∈ T then 1 else 0) := by
  rw [ThinProducts.column_count S T d, card_filter]
  simp only [Nat.cast_sum, Nat.cast_one, ite_mul, one_mul, zero_mul,
    ← sum_filter, filter_mem_eq_inter, univ_inter]

private theorem express (U : Heights) (a : ℤ) (d : ZMod 29) :
    profile (third U a 1) (third U a 2) d =
      ∑ i, digit (difference U (Multiplicative.ofAdd (-d)) i : ZMod 3) := by
  let f (i : ZMod 29) : ZMod 3 := ((U (Multiplicative.ofAdd i) - a : ℤ) : ZMod 3)
  have r (n : ZMod 3) :
      ((third U a n).card : ZMod 5) = ∑ i, markAt (f i) n := by
    simp only [third, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      f, markAt]
  have e (n m : ZMod 3) :
      (differenceCount (third U a n) (third U a m) d : ZMod 5) =
        ∑ i, markAt (f i) n * markAt (f (i - d)) m := by
    simp only [expand, third, mem_filter, mem_univ, true_and, markAt, f]
  have h (i : ZMod 29) :
      (difference U (Multiplicative.ofAdd (-d)) (Multiplicative.ofAdd i) : ZMod 3) =
        f i - f (i - d) := by
    simp only [difference, f, sub_eq_add_neg, ofAdd_add, Int.cast_add, Int.cast_neg]
    abel
  have ht := (Equiv.subRight d).sum_comp (fun i => offset (f i))
  change (∑ i, offset (f (i - d))) = ∑ i, offset (f i) at ht
  rw [profile, e, e, e, r, r, ← Multiplicative.ofAdd.sum_comp
    (fun i => digit (difference U (Multiplicative.ofAdd (-d)) i : ZMod 3))]
  simp only [← sum_add_distrib, ← sum_sub_distrib, local_identity, h]
  rw [sum_sub_distrib, sum_add_distrib, add_sub_assoc, sub_eq_zero.mpr ht.symm, add_zero]

variable {U V : Heights} {a b : ℤ}

/-- This test uses only multiplicities of directed displacements.
Each row may be centred independently. -/
theorem thirds (hc : Counts 0 U V) (a b : ℤ) (d : ZMod 29) :
    profile (third U a 1) (third U a 2) d + profile (third V b 1) (third V b 2) d = 0 := by
  rw [express, express]
  exact lag_sum hc _ (fun k => digit (k : ZMod 3)) (by decide)

private theorem interior (hu : Band U a 3) :
    third U a 1 = sites U (a + 1) ∧ third U a 2 = sites U (a + 2) := by
  have h (i) : U i = a ∨ U i = a + 1 ∨ U i = a + 2 ∨ U i = a + 3 := by
    have := hu.limits i
    omega
  constructor <;> ext i <;>
    simp only [third, sites, mem_filter, mem_univ, true_and] <;>
    rcases h (Multiplicative.ofAdd i) with e | e | e | e <;>
    rw [e] <;> simp <;> decide

/-- At span three neither endpoint mask occurs in the test. -/
theorem middle_profile (hc : Counts 0 U V) (hu : Band U a 3) (hv : Band V b 3) (d : ZMod 29) :
    profile (sites U (a + 1)) (sites U (a + 2)) d +
      profile (sites V (b + 1)) (sites V (b + 2)) d = 0 := by
  rw [← (interior hu).1, ← (interior hu).2, ← (interior hv).1, ← (interior hv).2]
  exact thirds hc a b d

end ConductorDescent.NineMotion
