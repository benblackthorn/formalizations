module

public import ConductorDescent.Applications.SoloRoster
import ConductorDescent.Applications.MotionReadCounts
import ConductorDescent.Applications.SoloRange0
import ConductorDescent.Applications.SoloRange16
import ConductorDescent.Applications.SoloRange32
import ConductorDescent.Applications.SoloRange48
import ConductorDescent.Applications.SoloRange64
import ConductorDescent.Applications.SoloRange80
import ConductorDescent.Applications.SoloRange96
import ConductorDescent.Applications.SoloRange112
import ConductorDescent.Applications.SoloRange128
import ConductorDescent.Applications.SoloRange144
import ConductorDescent.Applications.SoloRange160
import ConductorDescent.Applications.SoloRange176
import ConductorDescent.Applications.SoloRange192
import ConductorDescent.Applications.SoloRange208
import ConductorDescent.Applications.SoloRange224
import ConductorDescent.Applications.SoloRange240
import ConductorDescent.Applications.SoloRange256
import ConductorDescent.Applications.SoloRange272
import ConductorDescent.Applications.SoloRange288
import ConductorDescent.Applications.SoloRange304
import ConductorDescent.Applications.SoloRange320

/-!
# Both rows must split

Every actual refinement with a full row occurs opposite a
row that also splits at least one parity class.
-/

public section

namespace ConductorDescent.Solo

open Motion Refinement DigitCheck

theorem all_checked : Span 0 327 :=
  range_0
    |>.append range_16
    |>.append range_32
    |>.append range_48
    |>.append range_64
    |>.append range_80
    |>.append range_96
    |>.append range_112
    |>.append range_128
    |>.append range_144
    |>.append range_160
    |>.append range_176
    |>.append range_192
    |>.append range_208
    |>.append range_224
    |>.append range_240
    |>.append range_256
    |>.append range_272
    |>.append range_288
    |>.append range_304
    |>.append range_320

variable {U V : Heights} {n : ℕ}

theorem both_split (hn : n < 327) (hu : FourCodes U) (hv : FourCodes V)
    (hx : oddSites U = leftMask n) (hy : oddSites V = rightMask n) (hc : Counts 4 U V)
    (hf : Full U ∨ Full V) : ¬Unsplit 4 U ∧ ¬Unsplit 4 V := by
  have not_full {W : Heights} (h : Unsplit 4 W) : ¬Full W := by
    intro he
    obtain ⟨i, hi⟩ := he 1
    obtain ⟨j, hj⟩ := he 3
    change W i % 4 = 1 at hi
    change W j % 4 = 3 at hj
    have hh := h i j (by omega)
    omega
  have ha := all_checked n (Nat.zero_le _) hn
  exact ⟨fun h => hf.elim (not_full h) (ha true V U hv hu hy hc.swap h),
    fun h => hf.elim (ha false U V hu hv hx hc h) (not_full h)⟩

end ConductorDescent.Solo
