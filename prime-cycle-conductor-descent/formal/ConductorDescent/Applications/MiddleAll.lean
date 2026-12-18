module

public import ConductorDescent.Applications.MiddleMatrix
import ConductorDescent.Applications.MiddleRange0
import ConductorDescent.Applications.MiddleRange12
import ConductorDescent.Applications.MiddleRange24
import ConductorDescent.Applications.MiddleRange36
import ConductorDescent.Applications.MiddleRange48
import ConductorDescent.Applications.MiddleRange60
import ConductorDescent.Applications.MiddleRange72
import ConductorDescent.Applications.MiddleRange84
import ConductorDescent.Applications.MiddleRange96
import ConductorDescent.Applications.MiddleRange108
import ConductorDescent.Applications.MiddleRange120
import ConductorDescent.Applications.MiddleRange132
import ConductorDescent.Applications.MiddleRange144
import ConductorDescent.Applications.MiddleRange156
import ConductorDescent.Applications.MiddleRange168
import ConductorDescent.Applications.MiddleRange180
import ConductorDescent.Applications.MiddleRange192
import ConductorDescent.Applications.MiddleRange204
import ConductorDescent.Applications.MiddleRange216
import ConductorDescent.Applications.MiddleRange228
import ConductorDescent.Applications.MiddleRange240
import ConductorDescent.Applications.MiddleRange252
import ConductorDescent.Applications.MiddleRange264
import ConductorDescent.Applications.MiddleRange276
import ConductorDescent.Applications.MiddleRange288
import ConductorDescent.Applications.MiddleRange300
import ConductorDescent.Applications.MiddleRange312
import ConductorDescent.Applications.MiddleRange324

/-!
# All positions of the parity roster

Check both rows at every address and all admissible
choices of the middle-level size.
-/

public section

namespace ConductorDescent.MiddleMasks

theorem all_checked : Span 0 327 :=
  range_0
    |>.append range_12
    |>.append range_24
    |>.append range_36
    |>.append range_48
    |>.append range_60
    |>.append range_72
    |>.append range_84
    |>.append range_96
    |>.append range_108
    |>.append range_120
    |>.append range_132
    |>.append range_144
    |>.append range_156
    |>.append range_168
    |>.append range_180
    |>.append range_192
    |>.append range_204
    |>.append range_216
    |>.append range_228
    |>.append range_240
    |>.append range_252
    |>.append range_264
    |>.append range_276
    |>.append range_288
    |>.append range_300
    |>.append range_312
    |>.append range_324

end ConductorDescent.MiddleMasks
