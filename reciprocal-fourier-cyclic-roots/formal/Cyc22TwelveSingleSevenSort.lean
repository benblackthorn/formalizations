module

public import Cyc22TwelvePairIndex
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card

/-! Use one increasing pair of standard lifts, never an ordered-pair multiplicity or an arbitrary
  orientation. -/

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
namespace SingleSeven

open Legendre.Kary.Signed.Laurent.FourierNewton

open DoubleIndex (Pairs pair_size)

/-- Increasing ordered representatives of a residue pair. -/
@[expose] def Rising (p : Pairs) (z : K × K) : Prop :=
  z.1.val < z.2.val ∧ p.val = {z.1,z.2}

theorem order_exists (p : Pairs) : ∃ z, Rising p z := by
  obtain ⟨a,b,hab,he⟩ := Finset.card_eq_two.mp (pair_size p)
  have hn : a.val ≠ b.val := fun h => hab (ZMod.val_injective 11 h)
  rcases lt_or_gt_of_ne hn with h|h
  · exact ⟨(a,b),h,he⟩
  · refine ⟨(b,a),h,?_⟩
    change p.val = {b,a}
    rw [he]
    ext i
    simp [or_comm]

/-- Smaller representative in the chosen ordering of the pair. -/
@[expose] noncomputable def base (p : Pairs) : K := (order_exists p).choose.1
/-- Difference between the two ordered representatives. -/
@[expose] noncomputable def step (p : Pairs) : K := (order_exists p).choose.2 - base p

theorem sorted (p : Pairs) : Rising p (base p, base p + step p) := by
  unfold step
  rw [add_comm, sub_add_cancel]
  exact (order_exists p).choose_spec

theorem step_ne (p : Pairs) : step p ≠ 0 := by
  have hl : (base p).val < (base p + step p).val := (sorted p).1
  intro hz
  rw [hz,add_zero] at hl
  exact lt_irrefl _ hl

end SingleSeven
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
end
