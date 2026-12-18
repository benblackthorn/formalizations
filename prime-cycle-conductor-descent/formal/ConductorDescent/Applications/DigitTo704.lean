module

public import ConductorDescent.Applications.DigitSolved
import ConductorDescent.Applications.DigitInterval0
import ConductorDescent.Applications.DigitInterval32
import ConductorDescent.Applications.DigitInterval64
import ConductorDescent.Applications.DigitInterval96
import ConductorDescent.Applications.DigitInterval128
import ConductorDescent.Applications.DigitInterval160
import ConductorDescent.Applications.DigitInterval192
import ConductorDescent.Applications.DigitInterval224
import ConductorDescent.Applications.DigitInterval256
import ConductorDescent.Applications.DigitInterval288
import ConductorDescent.Applications.DigitInterval320
import ConductorDescent.Applications.DigitInterval352
import ConductorDescent.Applications.DigitInterval384
import ConductorDescent.Applications.DigitInterval416
import ConductorDescent.Applications.DigitInterval448
import ConductorDescent.Applications.DigitInterval480
import ConductorDescent.Applications.DigitInterval512
import ConductorDescent.Applications.DigitInterval544
import ConductorDescent.Applications.DigitInterval576
import ConductorDescent.Applications.DigitInterval608
import ConductorDescent.Applications.DigitInterval640
import ConductorDescent.Applications.DigitInterval672

/-!
# Verified digit systems 0 through 703

The intervals meet exactly at their endpoints.
-/

public section

namespace ConductorDescent.DigitCheck

private theorem strip_0 : Solved 0 128 :=
  solved_0
    |>.append solved_32
    |>.append solved_64
    |>.append solved_96

private theorem strip_128 : Solved 128 128 :=
  solved_128
    |>.append solved_160
    |>.append solved_192
    |>.append solved_224

private theorem strip_256 : Solved 256 128 :=
  solved_256
    |>.append solved_288
    |>.append solved_320
    |>.append solved_352

private theorem strip_384 : Solved 384 128 :=
  solved_384
    |>.append solved_416
    |>.append solved_448
    |>.append solved_480

private theorem strip_512 : Solved 512 128 :=
  solved_512
    |>.append solved_544
    |>.append solved_576
    |>.append solved_608

private theorem strip_640 : Solved 640 64 :=
  solved_640
    |>.append solved_672

theorem through_704 : Solved 0 704 :=
  strip_0
    |>.append strip_128
    |>.append strip_256
    |>.append strip_384
    |>.append strip_512
    |>.append strip_640

end ConductorDescent.DigitCheck
