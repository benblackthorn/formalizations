module

public import ConductorDescent.Interval.PrismCodes
import ConductorDescent.Interval.PrismTest00
import ConductorDescent.Interval.PrismTest01
import ConductorDescent.Interval.PrismTest02
import ConductorDescent.Interval.PrismTest03
import ConductorDescent.Interval.PrismTest04
import ConductorDescent.Interval.PrismTest05
import ConductorDescent.Interval.PrismTest06
import ConductorDescent.Interval.PrismTest07
import ConductorDescent.Interval.PrismTest08
import ConductorDescent.Interval.PrismTest09
import ConductorDescent.Interval.PrismTest10
import ConductorDescent.Interval.PrismTest11
import ConductorDescent.Interval.PrismTest12
import ConductorDescent.Interval.PrismTest13
import ConductorDescent.Interval.PrismTest14
import ConductorDescent.Interval.PrismTest15

/-!
# Accounting for every mask

For each of the sixteen centre patterns, the square sum of 140
and the two trace tests force membership in the specified list.
-/

public section

namespace ConductorDescent.Interval.Prism

universe u v

theorem checked (i : Fin 16) : accounts (canonical i) (survivors i) = true := by
  fin_cases i
  · exact test00
  · exact test01
  · exact test02
  · exact test03
  · exact test04
  · exact test05
  · exact test06
  · exact test07
  · exact test08
  · exact test09
  · exact test10
  · exact test11
  · exact test12
  · exact test13
  · exact test14
  · exact test15

end ConductorDescent.Interval.Prism
