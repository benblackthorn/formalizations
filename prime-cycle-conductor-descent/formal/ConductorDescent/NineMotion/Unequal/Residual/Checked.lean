module

import ConductorDescent.NineMotion.Unequal.Residual.First
import ConductorDescent.NineMotion.Unequal.Residual.Second
public import ConductorDescent.NineMotion.Unequal.Residual.Third
import ConductorDescent.NineMotion.Unequal.Residual.Fourth
import ConductorDescent.NineMotion.Unequal.Residual.Fifth
import ConductorDescent.NineMotion.Unequal.Residual.Last
import ConductorDescent.NineMotion.Capacity.Read

/-!
# Coverage of the capacity tests

The seeds with five sites occupy one consecutive interval of
150 positions. Each test takes twenty-five seeds together
with all twenty-eight nonzero dilations.
-/

public section

namespace ConductorDescent.NineMotion.Unequal

open OddCatalog Triples

private theorem fives : walk 30 seedColumn (fun _ => 1) 29 5 =
    2 ^ 183 - 2 ^ 33 := by decide +kernel

theorem five_range {u : ℕ} (hu : u < 12554) (hs : (seed u).card = 5) :
    33 ≤ u ∧ u < 183 := by
  have he := Capacity.interval_bit (i := u) (by decide : 33 ≤ 183)
  rw [← fives, bit_size (hu.trans_le (by decide)) (by decide)] at he
  exact he.mp hs

variable {u a d i : ℕ}

private theorem part (h : test a 25 = 0) (hl : a ≤ u) (hu : u < a+25)
    (hd : 0 < d) (he : d < 29) : ¬ (feasible (Capacity.sites u d)).testBit i = true := by
  intro ht
  have hx : (test a 25).testBit i = true := by
    refine Plane.anyBit_iff.mpr ⟨u-a, by omega, Plane.anyBit_iff.mpr ⟨d-1, by omega, ?_⟩⟩
    rwa [Nat.add_sub_of_le hl, Nat.sub_add_cancel hd]
  rw [h, Nat.zero_testBit] at hx
  exact Bool.false_ne_true hx

theorem not_feasible (hu : 33 ≤ u) (hv : u < 183) (hd : 0 < d) (he : d < 29) (i : ℕ) :
    ¬ (feasible (Capacity.sites u d)).testBit i = true := by
  by_cases h0 : u < 58
  · exact part masks_33 (by omega) (by omega) hd he
  by_cases h1 : u < 83
  · exact part masks_58 (by omega) (by omega) hd he
  by_cases h2 : u < 108
  · exact part masks_83 (by omega) (by omega) hd he
  by_cases h3 : u < 133
  · exact part masks_108 (by omega) (by omega) hd he
  by_cases h4 : u < 158
  · exact part masks_133 (by omega) (by omega) hd he
  exact part masks_158 (by omega) (by omega) hd he

end ConductorDescent.NineMotion.Unequal
