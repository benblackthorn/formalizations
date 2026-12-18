module

public import ConductorDescent.Applications.CoverRange
public import ConductorDescent.Applications.DifferenceSpan
import ConductorDescent.Applications.CoverCheck4
import ConductorDescent.Applications.CoverCheck5
import ConductorDescent.Applications.CoverCheck9Z2
import ConductorDescent.Applications.CoverCheck9Z2Part2
import ConductorDescent.Applications.CoverCheck9Z3
import ConductorDescent.Applications.CoverCheck9Z4
import ConductorDescent.Applications.CoverCheck9Z5
import ConductorDescent.Applications.CoverCheck9Z9
import ConductorDescent.Applications.CoverCheck10Z2
import ConductorDescent.Applications.CoverCheck10Z2Part2
import ConductorDescent.Applications.CoverCheck10Z2Part3
import ConductorDescent.Applications.CoverCheck10Z3
import ConductorDescent.Applications.CoverCheck10Z4
import ConductorDescent.Applications.CoverCheck10Z5
import ConductorDescent.Applications.CoverCheck10Z9

/-!
# All twenty combinations of size and triple

The short sides have size four, five, nine or ten. Taking a
complementary set of unused differences will also cover
sizes twenty, nineteen, fifteen and fourteen respectively.
-/

public section

namespace ConductorDescent.ThinProducts

open DifferenceTests

/-- The four lengths used for the direct search. -/
@[expose]
def Short (m : ℕ) : Prop := m = 4 ∨ m = 5 ∨ m = 9 ∨ m = 10

theorem checked {z : ZMod 29} {m : ℕ} (hz : Normal z) (hm : Short m) :
    Checked z.val m 0 29 := by
  rcases hm with rfl | rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl | rfl | rfl
  · exact checks_2_4_0
  · exact checks_3_4_0
  · exact checks_4_4_0
  · exact checks_5_4_0
  · exact checks_9_4_0
  · exact checks_2_5_0
  · exact checks_3_5_0
  · exact checks_4_5_0
  · exact checks_5_5_0
  · exact checks_9_5_0
  · exact checks_2_9_0
      |>.append checks_2_9_6
      |>.append checks_2_9_14
      |>.append checks_2_9_16
      |>.append checks_2_9_17
      |>.append checks_2_9_20
      |>.append checks_2_9_25
      |>.append checks_2_9_27
      |>.append checks_2_9_28
  · exact checks_3_9_0
      |>.append checks_3_9_13
      |>.append checks_3_9_27
      |>.append checks_3_9_28
  · exact checks_4_9_0
      |>.append checks_4_9_18
      |>.append checks_4_9_28
  · exact checks_5_9_0
      |>.append checks_5_9_23
  · exact checks_9_9_0
      |>.append checks_9_9_20
      |>.append checks_9_9_27
  · exact checks_2_10_0
      |>.append checks_2_10_5
      |>.append checks_2_10_7
      |>.append checks_2_10_11
      |>.append checks_2_10_14
      |>.append checks_2_10_16
      |>.append checks_2_10_17
      |>.append checks_2_10_18
      |>.append checks_2_10_20
      |>.append checks_2_10_22
      |>.append checks_2_10_24
      |>.append checks_2_10_26
      |>.append checks_2_10_27
      |>.append checks_2_10_28
  · exact checks_3_10_0
      |>.append checks_3_10_6
      |>.append checks_3_10_16
      |>.append checks_3_10_24
      |>.append checks_3_10_27
      |>.append checks_3_10_28
  · exact checks_4_10_0
      |>.append checks_4_10_9
      |>.append checks_4_10_20
      |>.append checks_4_10_26
      |>.append checks_4_10_28
  · exact checks_5_10_0
      |>.append checks_5_10_15
      |>.append checks_5_10_22
      |>.append checks_5_10_25
      |>.append checks_5_10_28
  · exact checks_9_10_0
      |>.append checks_9_10_17
      |>.append checks_9_10_20
      |>.append checks_9_10_21
      |>.append checks_9_10_24
      |>.append checks_9_10_28

end ConductorDescent.ThinProducts
