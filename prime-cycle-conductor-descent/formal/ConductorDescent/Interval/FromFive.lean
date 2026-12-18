module

public import ConductorDescent.Interval.AssemblyConclusion
public import ConductorDescent.Interval.NineteenTime
import ConductorDescent.Interval.AssemblyLower
import ConductorDescent.Interval.Small.Eleven
import ConductorDescent.Interval.Small.Thirteen
import ConductorDescent.Interval.Small.Fourteen
import ConductorDescent.Interval.Small.Fifteen
import ConductorDescent.Interval.Small.Seventeen
import ConductorDescent.Interval.SixteenEndpoint

/-!
# The interval for least prime five

Through eighteen the individual group-order arguments give descent.
At nineteen it is enough to exclude the cyclic pair.
-/

public section

namespace ConductorDescent.Interval

universe u

variable {k : ℕ} {G : Type u} [Group G] [Fintype G]

theorem five_through_eighteen (hk : 1 < k) (ko : Odd k) (least : 5 = k.minFac)
    (n : 1 < Fintype.card G) (hi : Fintype.card G ≤ 18) (ft : FeitThompson G) :
    (legendrePairs k G).Nonempty → Assembly.Result k 5 G := by
  by_cases low : Fintype.card G ≤ 9
  · exact Assembly.lower hk ko least n (by omega) ft (.inr (by omega))
  rcases show (Fintype.card G = 10 ∨ Fintype.card G = 12) ∨ Fintype.card G = 11 ∨
      Fintype.card G = 13 ∨ Fintype.card G = 14 ∨ Fintype.card G = 15 ∨
      Fintype.card G = 16 ∨ Fintype.card G = 17 ∨ Fintype.card G = 18 by omega with
    h | h | h | h | h | h | h | h
  · exact Small.ten_or_twelve ko least h
  · exact Small.eleven ko least h
  · exact Small.thirteen ko least h ft
  · exact Small.fourteen ko least h
  · exact Small.fifteen ko least h
  · exact SignedEven.at_sixteen ko least h
  · exact Small.seventeen ko least h
  exact SignedEven.at_eighteen ko least h

/-- The full interval at five follows from the cyclic obstruction at nineteen. -/
theorem from_five (no : NoPairAtNineteen) (hk : 1 < k) (ko : Odd k)
    (least : 5 = k.minFac) (n : 1 < Fintype.card G) (hi : Fintype.card G ≤ 4 * 5 - 1)
    (ft : FeitThompson G) : (legendrePairs k G).Nonempty → Assembly.Result k 5 G := by
  by_cases top : Fintype.card G = 19
  · intro pair
    exact (pair.ne_empty (nineteen_empty no ko least top)).elim
  exact five_through_eighteen hk ko least n (by omega) ft

end ConductorDescent.Interval
