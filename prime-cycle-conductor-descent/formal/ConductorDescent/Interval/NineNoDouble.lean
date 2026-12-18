module

public import ConductorDescent.Interval.FibreCuts
import ConductorDescent.Interval.NineMatching
import ConductorDescent.Interval.NineTest

/-!
# Two seven-by-seven rectangles

In a group of order twenty-seven, even two pooled
rectangles cannot have all lag counts divisible by seven.
The four site sets may overlap in any fashion.
-/

public section

namespace ConductorDescent.Interval.Nine

universe u v

open Boundary Finset
open scoped Classical

theorem no_two {G : Type u} [Group G] [Fintype G] {S T U V : Finset G}
    (n : Fintype.card G = 27) (s : S.card = 7) (t : T.card = 7)
    (u : U.card = 7) (v : V.card = 7)
    (dv : ∀ x, 7 ∣ cuts S T x + cuts U V x) : False := by
  obtain ⟨π, onto⟩ := third n
  obtain ⟨a, ha, b, hb, ok⟩ := check_pair n onto s t u v dv
  exact Bool.false_ne_true ((incompatible ha hb).symm.trans ok)

end ConductorDescent.Interval.Nine
