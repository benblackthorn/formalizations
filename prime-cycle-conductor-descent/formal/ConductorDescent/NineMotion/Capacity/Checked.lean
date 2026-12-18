module

import ConductorDescent.NineMotion.Capacity.First
import ConductorDescent.NineMotion.Capacity.Second
public import ConductorDescent.NineMotion.Capacity.Third
import ConductorDescent.NineMotion.Capacity.Last

/-!
# Coverage of the small-factor checks

Each small mask is checked at all twenty-eight nonzero
dilations. The same tests bound one lag on ordinary records
and the four selected lags on the remaining records.
-/

public section

namespace ConductorDescent.NineMotion.Capacity

private def Passed (a n : ℕ) : Prop :=
  ∀ u, a ≤ u → u < a + n → ∀ d, 0 < d → d < 29 →
    ∀ i, ¬ (violation (sites u d)).testBit i = true

private theorem part {a n : ℕ} (h : test a n = 0) : Passed a n := by
  intro u hl hu d hd he i hi
  have hx : (test a n).testBit i = true := by
    refine Plane.anyBit_iff.mpr ⟨u-a, by omega, Plane.anyBit_iff.mpr ⟨d-1, by omega, ?_⟩⟩
    rwa [Nat.add_sub_of_le hl, Nat.sub_add_cancel hd]
  rw [h, Nat.zero_testBit] at hx
  exact Bool.false_ne_true hx

private theorem Passed.more {a n m : ℕ} (h : Passed a n) (k : test (a+n) m = 0) :
    Passed a (n+m) := by
  intro u hl hu
  by_cases hb : u < a + n
  · exact h u hl hb
  exact part k _ (by omega) (by omega)

private theorem batch0 : Passed 0 48 :=
  (part masks_0) |>.more masks_4 |>.more masks_8 |>.more masks_12
    |>.more masks_16 |>.more masks_20 |>.more masks_24 |>.more masks_28
    |>.more masks_32 |>.more masks_36 |>.more masks_40 |>.more masks_44

private theorem batch48 : Passed 48 48 :=
  (part masks_48) |>.more masks_52 |>.more masks_56 |>.more masks_60
    |>.more masks_64 |>.more masks_68 |>.more masks_72 |>.more masks_76
    |>.more masks_80 |>.more masks_84 |>.more masks_88 |>.more masks_92

private theorem batch96 : Passed 96 48 :=
  (part masks_96) |>.more masks_100 |>.more masks_104 |>.more masks_108
    |>.more masks_112 |>.more masks_116 |>.more masks_120 |>.more masks_124
    |>.more masks_128 |>.more masks_132 |>.more masks_136 |>.more masks_140

private theorem batch144 : Passed 144 39 :=
  (part masks_144) |>.more masks_148 |>.more masks_152 |>.more masks_156
    |>.more masks_160 |>.more masks_164 |>.more masks_168 |>.more masks_172
    |>.more masks_176 |>.more masks_180

theorem no_violation {u d : ℕ} (hu : u < 183) (hd : 0 < d) (he : d < 29) (i : ℕ) :
    ¬ (violation (sites u d)).testBit i = true := by
  by_cases ha : u < 48
  · exact batch0 u (by omega) ha d hd he i
  by_cases hb : u < 96
  · exact batch48 u (by omega) hb d hd he i
  by_cases hc : u < 144
  · exact batch96 u (by omega) hc d hd he i
  exact batch144 u (by omega) hu d hd he i

end ConductorDescent.NineMotion.Capacity
