module

public import ConductorDescent.Applications.DigitSolved
import ConductorDescent.Applications.DigitInterval2016
import ConductorDescent.Applications.DigitInterval2048
import ConductorDescent.Applications.DigitInterval2080
import ConductorDescent.Applications.DigitInterval2112
import ConductorDescent.Applications.DigitInterval2144
import ConductorDescent.Applications.DigitInterval2176
import ConductorDescent.Applications.DigitInterval2208
import ConductorDescent.Applications.DigitInterval2240
import ConductorDescent.Applications.DigitInterval2272
import ConductorDescent.Applications.DigitInterval2304
import ConductorDescent.Applications.DigitInterval2336
import ConductorDescent.Applications.DigitInterval2368
import ConductorDescent.Applications.DigitInterval2400
import ConductorDescent.Applications.DigitInterval2432
import ConductorDescent.Applications.DigitInterval2464
import ConductorDescent.Applications.DigitInterval2496
import ConductorDescent.Applications.DigitInterval2528
import ConductorDescent.Applications.DigitInterval2560

/-!
# Verified digit systems 2016 through 2591

The intervals meet exactly at their endpoints.
-/

public section

namespace ConductorDescent.DigitCheck

private theorem strip_2016 : Solved 2016 128 :=
  solved_2016
    |>.append solved_2048
    |>.append solved_2080
    |>.append solved_2112

private theorem strip_2144 : Solved 2144 128 :=
  solved_2144
    |>.append solved_2176
    |>.append solved_2208
    |>.append solved_2240

private theorem strip_2272 : Solved 2272 128 :=
  solved_2272
    |>.append solved_2304
    |>.append solved_2336
    |>.append solved_2368

private theorem strip_2400 : Solved 2400 128 :=
  solved_2400
    |>.append solved_2432
    |>.append solved_2464
    |>.append solved_2496

private theorem strip_2528 : Solved 2528 64 :=
  solved_2528
    |>.append solved_2560

theorem through_2592 : Solved 2016 576 :=
  strip_2016
    |>.append strip_2144
    |>.append strip_2272
    |>.append strip_2400
    |>.append strip_2528

end ConductorDescent.DigitCheck
