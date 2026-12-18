module

public import ConductorDescent.Applications.DigitSolved
import ConductorDescent.Applications.DigitInterval704
import ConductorDescent.Applications.DigitInterval736
import ConductorDescent.Applications.DigitInterval768
import ConductorDescent.Applications.DigitInterval800
import ConductorDescent.Applications.DigitInterval832
import ConductorDescent.Applications.DigitInterval864
import ConductorDescent.Applications.DigitInterval896
import ConductorDescent.Applications.DigitInterval928
import ConductorDescent.Applications.DigitInterval960
import ConductorDescent.Applications.DigitInterval992
import ConductorDescent.Applications.DigitInterval1024
import ConductorDescent.Applications.DigitInterval1056
import ConductorDescent.Applications.DigitInterval1088
import ConductorDescent.Applications.DigitInterval1120
import ConductorDescent.Applications.DigitInterval1152
import ConductorDescent.Applications.DigitInterval1184
import ConductorDescent.Applications.DigitInterval1216
import ConductorDescent.Applications.DigitInterval1248
import ConductorDescent.Applications.DigitInterval1280
import ConductorDescent.Applications.DigitInterval1312
import ConductorDescent.Applications.DigitInterval1344
import ConductorDescent.Applications.DigitInterval1376

/-!
# Verified digit systems 704 through 1399

The intervals meet exactly at their endpoints.
-/

public section

namespace ConductorDescent.DigitCheck

private theorem strip_704 : Solved 704 128 :=
  solved_704
    |>.append solved_736
    |>.append solved_768
    |>.append solved_800

private theorem strip_832 : Solved 832 128 :=
  solved_832
    |>.append solved_864
    |>.append solved_896
    |>.append solved_928

private theorem strip_960 : Solved 960 128 :=
  solved_960
    |>.append solved_992
    |>.append solved_1024
    |>.append solved_1056

private theorem strip_1088 : Solved 1088 128 :=
  solved_1088
    |>.append solved_1120
    |>.append solved_1152
    |>.append solved_1184

private theorem strip_1216 : Solved 1216 128 :=
  solved_1216
    |>.append solved_1248
    |>.append solved_1280
    |>.append solved_1312

private theorem strip_1344 : Solved 1344 56 :=
  solved_1344
    |>.append solved_1376

theorem through_1400 : Solved 704 696 :=
  strip_704
    |>.append strip_832
    |>.append strip_960
    |>.append strip_1088
    |>.append strip_1216
    |>.append strip_1344

end ConductorDescent.DigitCheck
