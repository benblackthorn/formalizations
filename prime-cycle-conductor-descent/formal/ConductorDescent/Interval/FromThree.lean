module

public import ConductorDescent.Interval.Small.Descent
public import ConductorDescent.Interval.Small.Eleven.Symmetry
import ConductorDescent.Interval.AssemblyLower
import ConductorDescent.Interval.Small.Six
import ConductorDescent.Interval.Small.SeptetSeven
import ConductorDescent.Interval.Small.Eight.Conclusion
import ConductorDescent.Interval.Small.Nine.Conclusion
import ConductorDescent.SmallNorm.Three
import ConductorDescent.SmallNorm.SeptDescent

/-!
# The interval at least prime three

The last case takes as input the descent of the rows with separated
lags. The separation itself is a consequence of positivity and the
three finite tests at order eleven.
-/

public section

namespace ConductorDescent.Interval

universe u

variable {k : ℕ} {G : Type u} [Group G] [Fintype G]

theorem through_ten (hk : 1 < k) (ho : Odd k) (least : 3 = k.minFac)
    (n : 1 < Fintype.card G) (hi : Fintype.card G ≤ 10) (ft : FeitThompson G) :
    (legendrePairs k G).Nonempty → Assembly.Result k 3 G := by
  by_cases low : Fintype.card G ≤ 5
  · exact Assembly.lower hk ho least n (by omega) ft (.inr (by omega))
  rcases show Fintype.card G = 6 ∨ Fintype.card G = 7 ∨ Fintype.card G = 8 ∨
      Fintype.card G = 9 ∨ Fintype.card G = 10 by omega with e | e | e | e | e
  · exact Small.six ho least e
  · exact Small.Septet.seven ho least e
  · exact Small.EightSites.at_eight ho least e
  · exact Small.NineSites.at_nine ho least e
  refine Small.descent ho least (by omega) (SmallNorm.three ho least (by omega)) ?_
  intro A B pair sa sb
  obtain ⟨dv,p⟩ := SmallNorm.Time.Ten.signed_ten ho least e pair sa sb
  exact ⟨11,1,by decide,dv,by omega,p⟩

theorem from_three (hk : 1 < k) (ho : Odd k) (least : 3 = k.minFac)
    (n : 1 < Fintype.card G) (hi : Fintype.card G ≤ 11) (ft : FeitThompson G)
    (last : Fintype.card G = 11 → ∀ A B : G → ℂ, (A,B) ∈ legendrePairs k G →
      (rowSum A = -1 ∨ rowSum A = 1) → (rowSum B = -1 ∨ rowSum B = 1) →
      SmallNorm.Time.Eleven.Ternary.Separated A B → Small.Reached k A B) :
    (legendrePairs k G).Nonempty → Assembly.Result k 3 G := by
  by_cases size : Fintype.card G = 11
  · refine Small.descent ho least (by omega) (SmallNorm.three ho least hi) ?_
    intro A B pair sa sb
    exact last size A B pair sa sb (Small.ElevenSites.separated ho least size pair sa sb)
  exact through_ten hk ho least n (by omega) ft

end ConductorDescent.Interval
