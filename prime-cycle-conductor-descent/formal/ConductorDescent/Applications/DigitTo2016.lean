module

public import ConductorDescent.Applications.DigitSolved
import ConductorDescent.Applications.DigitInterval1408
import ConductorDescent.Applications.DigitInterval1440
import ConductorDescent.Applications.DigitInterval1472
import ConductorDescent.Applications.DigitInterval1504
import ConductorDescent.Applications.DigitInterval1536
import ConductorDescent.Applications.DigitInterval1568
import ConductorDescent.Applications.DigitInterval1600
import ConductorDescent.Applications.DigitInterval1632
import ConductorDescent.Applications.DigitInterval1664
import ConductorDescent.Applications.DigitInterval1696
import ConductorDescent.Applications.DigitInterval1728
import ConductorDescent.Applications.DigitInterval1760
import ConductorDescent.Applications.DigitInterval1792
import ConductorDescent.Applications.DigitInterval1824
import ConductorDescent.Applications.DigitInterval1856
import ConductorDescent.Applications.DigitInterval1888
import ConductorDescent.Applications.DigitInterval1920
import ConductorDescent.Applications.DigitInterval1952
import ConductorDescent.Applications.DigitInterval1984

/-!
# Verified digit systems 1408 through 2015

The intervals meet exactly at their endpoints.
-/

public section

namespace ConductorDescent.DigitCheck

private theorem strip_1408 : Solved 1408 128 :=
  solved_1408
    |>.append solved_1440
    |>.append solved_1472
    |>.append solved_1504

private theorem strip_1536 : Solved 1536 128 :=
  solved_1536
    |>.append solved_1568
    |>.append solved_1600
    |>.append solved_1632

private theorem strip_1664 : Solved 1664 128 :=
  solved_1664
    |>.append solved_1696
    |>.append solved_1728
    |>.append solved_1760

private theorem strip_1792 : Solved 1792 128 :=
  solved_1792
    |>.append solved_1824
    |>.append solved_1856
    |>.append solved_1888

private theorem strip_1920 : Solved 1920 96 :=
  solved_1920
    |>.append solved_1952
    |>.append solved_1984

theorem through_2016 : Solved 1408 608 :=
  strip_1408
    |>.append strip_1536
    |>.append strip_1664
    |>.append strip_1792
    |>.append strip_1920

end ConductorDescent.DigitCheck
