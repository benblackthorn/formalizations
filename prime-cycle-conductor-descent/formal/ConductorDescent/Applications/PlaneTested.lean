module

public import ConductorDescent.Applications.PlaneSearch
import ConductorDescent.Applications.DifferenceBits
import ConductorDescent.Applications.PlaneRange1
import ConductorDescent.Applications.PlaneRange2
import ConductorDescent.Applications.PlaneRange3
import ConductorDescent.Applications.PlaneRange4
import ConductorDescent.Applications.PlaneRange5
import ConductorDescent.Applications.PlaneRange6
import ConductorDescent.Applications.PlaneRange7
import ConductorDescent.Applications.PlaneRange8
import ConductorDescent.Applications.PlaneRange9

/-!
# Assembling the finite intervals

The code of any admissible sorted triple lies in [0,2197).
Reading the three nested loops covers each such code.
-/

public section

namespace ConductorDescent.Plane

open DifferenceTests

private def Covered (lo hi : ℕ) : Prop :=
  ∀ a b c, 1 < a → a < b → b < c → c < 13 → lo ≤ key a b c → key a b c < hi →
    checkClasses a b c = true

private theorem from_check {lo hi : ℕ} (h : interval lo hi = true) : Covered lo hi := by
  intro a b c ha hab hbc hc hl hu
  unfold interval at h
  have h₁ := below_at h hc
  have h₂ := below_at h₁ hbc
  have he := below_at h₂ hab
  rw [Bool.or_eq_true, decide_eq_true_eq] at he
  exact he.resolve_left (by omega)

private theorem join {lo mid hi : ℕ} (h : Covered lo mid) (g : Covered mid hi) :
    Covered lo hi := by
  intro a b c ha hab hbc hc hl hu
  by_cases ht : key a b c < mid
  · exact h a b c ha hab hbc hc hl ht
  exact g a b c ha hab hbc hc (Nat.le_of_not_gt ht) hu

private theorem every : Covered 0 2197 :=
  join
    (join
      (join
        (join
          (from_check range_0_1250)
          (join (from_check range_1250_1433) (from_check range_1433_1434)))
        (join
          (from_check range_1434_1588)
          (join (from_check range_1588_1601) (from_check range_1601_1615))))
      (join
        (join
          (from_check range_1615_1616)
          (join (from_check range_1616_1758) (from_check range_1758_1770)))
        (join
          (join (from_check range_1770_1798) (from_check range_1798_1809))
          (join (from_check range_1809_1927) (from_check range_1927_1939)))))
    (join
      (join
        (join
          (from_check range_1939_1953)
          (join (from_check range_1953_1965) (from_check range_1965_1966)))
        (join
          (join (from_check range_1966_1992) (from_check range_1992_2096))
          (join (from_check range_2096_2109) (from_check range_2109_2123))))
      (join
        (join
          (from_check range_2123_2124)
          (join (from_check range_2124_2147) (from_check range_2147_2152)))
        (join
          (join (from_check range_2152_2162) (from_check range_2162_2166))
          (join (from_check range_2166_2173) (from_check range_2173_2197)))))

theorem tested {a b c : ℕ} (ha : 1 < a) (hab : a < b) (hbc : b < c) (hc : c < 13) :
    checkClasses a b c = true :=
  every a b c ha hab hbc hc (Nat.zero_le _) (by unfold key; omega)

end ConductorDescent.Plane
