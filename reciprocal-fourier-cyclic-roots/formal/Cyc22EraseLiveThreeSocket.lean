module

public import Cyc22EraseLiveThreeSight

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

/- A sole allowed free slot, or none. The free value is recovered by
   read_latch at the same primitive root, not chosen independently. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Probe
open scoped BigOperators Classical

/-- Slot coefficient retained only when there is exactly one doubled row key. -/
@[expose] def tip (R : Finset G) (u : ℂ) : ℂ := if (doubled R).card = 1 then u else 0

theorem socket {a : Bool} {R : Finset G} {Y : Finset Axis}
    (small : (doubled R).card ≤ 1)
    (one : (doubled R).card = 1 → Y = {slot a})
    (zero : (doubled R).card = 0 → Y = ∅)
    (apart : ∀ x ∈ alone R, x ∉ Y) (B U : Axis → ℂ)
    (onM : ∀ x ∈ alone R, B x = 2 * U x)
    (rest : ∀ x, x ∉ alone R → x ∉ Y → B x = 0) :
    B = coat a (alone R) U (tip R (B (slot a))) := by
  funext x
  unfold coat tip
  by_cases p : (doubled R).card = 1
  · rw [ite_eq_left p]
    have k : ∀ x, x ∈ Y ↔ x = slot a := by
      intro j
      rw [one p,Finset.mem_singleton]
    by_cases e : x = slot a
    · have m : x ∉ alone R := fun h => apart x h ((k x).mpr e)
      rw [ite_eq_right m,ite_eq_left e,zero_add,e]
    rw [ite_eq_right e,add_zero]
    by_cases m : x ∈ alone R
    · rw [ite_eq_left m,onM x m]
    rw [ite_eq_right m,rest x m (fun h => e ((k x).mp h))]
  rw [ite_eq_right p]
  have erase : (if x = slot a then (0:ℂ) else 0) = 0 := by
    by_cases h : x = slot a <;> simp [h]
  rw [erase,add_zero]
  by_cases m : x ∈ alone R
  · rw [ite_eq_left m,onM x m]
  rw [ite_eq_right m,rest x m]
  rw [zero (Nat.lt_one_iff.mp (lt_of_le_of_ne small p))]
  simp

theorem no_zero {c z : ℂ} (h : c ≠ 0) : c*z ≠ 0 ↔ z ≠ 0 := by
  constructor
  · intro ne hz
    exact ne (by rw [hz,mul_zero])
  · exact mul_ne_zero h

variable {q : ℂ} {h w : G → ℂ} {R C : Finset G}

theorem right_slots (hq : IsPrimitiveRoot q 22) (line : Lines q R C h w)
    (seats : Seats R C) (small : (doubled R).card ≤ 1) :
    lo (wave q w) = coat false (alone R) (core q false (hi w))
      (tip R (lo (wave q w) 1)) := by
  apply socket (a := false) (Y := missed R) small
  · exact fun n => (seats.pivot n).2
  · exact fun n => Finset.card_eq_zero.mp ((complementary R seats.row).2.trans n)
  · exact fun _ hx bad => (Finset.mem_filter.mp bad).2.2 (Finset.mem_filter.mp hx).2.2
  · exact fun _ hx => M_value hq line hx
  · intro x m out
    apply selected_zero line
    by_contra e
    by_cases o : od x ∈ R
    · exact m (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e,o⟩)
    exact out (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e,o⟩)

theorem left_slots (hq : IsPrimitiveRoot q 22) (line : Lines q R C h w)
    (seats : Seats R C) (small : (doubled R).card ≤ 1) :
    (fun x => 22 * hi h x) = coat true (alone R) (core q true (lo (wave q h)))
      (tip R (22 * hi h 0)) := by
  apply socket (a := true) (Y := doubled R) small
  · exact fun n => (seats.pivot n).1
  · exact fun n => Finset.card_eq_zero.mp n
  · exact fun _ hx bad => (Finset.mem_filter.mp hx).2.1 (Finset.mem_filter.mp bad).2.1
  · intro x hx
    change 22 * hi h x = 2 * beam q (lo (wave q h)) (-x)
    rw [inverse_even hq,lo,outside line.1 (Finset.mem_filter.mp hx).2.1]
    ring
  · intro x m out
    have e : od x ∉ R := by
      intro o
      by_cases u : ev x ∈ R
      · exact out (Finset.mem_filter.mpr ⟨Finset.mem_univ _,u,o⟩)
      exact m (Finset.mem_filter.mpr ⟨Finset.mem_univ _,u,o⟩)
    change 22 * h (od x) = 0
    rw [outside line.1 e,mul_zero]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Probe
end
