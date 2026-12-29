module

public import Cyc22BalancedShiftSeed

/-!
# Integer antidifferences with the wrap at the eleventh site
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Use the least residue only to pick the basepoint of the primitive. -/
@[expose] def beforeSite (x : F) : Finset F :=
  Finset.univ.filter fun i : F => i.val < x.val

/-- Partial sums of a table row over the preceding residues. -/
@[expose] def up (f : Tab) : Tab :=
  fun x i => ∑ s ∈ beforeSite i, f x s

/-- Cyclic forward difference of the second table equals the first. -/
abbrev Step (f g : Tab) : Prop := ∀ x i, g x (i+1) - g x i = f x i

private theorem prefix_step (i : F) :
    insert i (beforeSite i) =
      if (i+1).val = 0 then Finset.univ else beforeSite (i+1) := by
  have h : ((i+1).val = 0 ∧ i.val = 10) ∨ (i+1).val = i.val + 1 := by
    exact (show ∀ j : F, ((j+1).val = 0 ∧ j.val = 10) ∨ (j+1).val = j.val+1 by decide) i
  have eq (x : F) : x = i ↔ x.val = i.val := by
    constructor
    · rintro rfl; rfl
    · intro e
      have hh := congrArg (fun n : ℕ => (n : F)) e
      simpa only [ZMod.natCast_zmod_val] using hh
  ext x
  have hx : x.val < 11 := ZMod.val_lt x
  split
  · simp only [beforeSite, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
      true_and, eq, iff_true]
    omega
  · simp only [beforeSite, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, eq]
    omega

theorem Seed.step {c : Cut} {f : Tab} (h : Seed c f) : Step f (up f) := by
  intro x i
  have hi : i ∉ beforeSite i := by simp [beforeSite]
  have he : ∑ s ∈ insert i (beforeSite i), f x s = ∑ s ∈ beforeSite (i+1), f x s := by
    rw [prefix_step]
    split
    · rename_i hz
      have ht : beforeSite (i+1) = ∅ := by simp [beforeSite,hz]
      rw [ht, Finset.sum_empty, h.mean x]
    · rfl
  rw [Finset.sum_insert hi] at he
  unfold up
  exact sub_eq_iff_eq_add.mpr he.symm

theorem Supported.up {c : Cut} {f : Tab} (h : Supported c f) :
    Supported c (CyclicLift.up f) := by
  intro x hx i
  unfold CyclicLift.up
  exact Finset.sum_eq_zero fun s _ => h x hx s

theorem Step.price {f g : Tab} (v : Step f g) (w : F → ℤ) (d i : F) :
    takeAt w g d (i+1) - takeAt w g d i = takeAt w f d i := by
  unfold takeAt
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [← mul_sub, show i+1-d*x = i-d*x+1 by ring, v x (i-d*x)]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift
end
