module

public import Cyc22PaleySevenFourBands
public import Cyc22PaleySevenFourWords
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenField.FourRow

open SixField

/-- List of all residues modulo eleven in increasing order. -/
abbrev cycle : List F := [0,1,2,3,4,5,6,7,8,9,10]

/-- Repeated concatenation of the full residue list. -/
@[expose] def pad : ℕ → List F
  | 0 => []
  | n+1 => cycle ++ pad n

theorem cycle_slot : ∀ i : F, tally i cycle = 1 := by decide

theorem pad_size (n : ℕ) : (pad n).length = 11*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pad,List.length_append,ih,show cycle.length = 11 by rfl,Nat.mul_succ,Nat.add_comm]

theorem cycle_wave (q : C22ProjectiveRoot) : readAt (capWave q) cycle = 0 := by
  rw [read_slots]
  simpa only [cycle_slot,Nat.cast_one,one_mul,mul_one] using
    capWave_sum q (show (1 : F) ≠ 0 by decide)

theorem pad_wave (q : C22ProjectiveRoot) (n : ℕ) : readAt (capWave q) (pad n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pad,read_append,cycle_wave,ih,zero_add]

theorem pad_jet {i : ℕ} (hi : i = 2 ∨ i = 4) (n : ℕ) : jet i (pad n) = 0 := by
  have hx : jet i cycle = 0 := by rcases hi with rfl|rfl <;> decide
  induction n with
  | zero => rfl
  | succ n ih => rw [pad,jet_append,hx,ih,zero_add]

namespace Six

variable (r : Six)

theorem price_size : r.up.length = (r.down ++ pad 10).length := by
  have h1 : r.w1.length = 6 := rfl
  have h2 : r.w2.length = 15 := rfl
  have h3 : r.w3.length = 20 := rfl
  have h4 : r.w4.length = 15 := rfl
  have h5 : r.w5.length = 6 := rfl
  have h6 : r.w6.length = 1 := rfl
  simp only [up,down,square,List.length_append,mix_length,pad_size,h1,h2,h3,h4,h5,h6]
  rfl

/-- Padding is a full cyclotomic multiple; no integral coefficient is
assumed zero. The same groups are compared before the mod-eleven step. -/
theorem price_jet {q : C22ProjectiveRoot} (h : Hits q r)
    {i : ℕ} (hi : i = 2 ∨ i = 4) : jet i r.up - jet i r.down = 0 := by
  have hw : readAt (capWave q) r.up = readAt (capWave q) (r.down ++ pad 10) := by
    rw [read_append,pad_wave,add_zero,r.wave q h]
  have he := jet_equal r.price_size hw i
  rw [jet_append,pad_jet hi,add_zero] at he
  exact sub_eq_zero.mpr he

end Six

end SevenField.FourRow

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
