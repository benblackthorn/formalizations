module

public import ConductorDescent.NineMotion.Middle.Pages
import ConductorDescent.NineMotion.Middle.Batch0
import ConductorDescent.NineMotion.Middle.Batch9
import ConductorDescent.NineMotion.Middle.Batch18
import ConductorDescent.NineMotion.Middle.Batch27
import ConductorDescent.NineMotion.Middle.Batch36
import ConductorDescent.NineMotion.Middle.Batch45

/-!
# The first count

Of the 3,188,646 nonzero keys, 3,071,152 fail a necessary
test. Including zero leaves at most 117,495 cases.
-/

public section

namespace ConductorDescent.NineMotion.Middle.Scan.Pages

theorem discarded : Tally removed (start 0) (finish 53) 3071152 := by
  have h9 := Tally.join (k := 1018581) batch0 batch9
    (by decide) (by decide) (by decide) (by decide)
  have h18 := Tally.join (k := 1530094) h9 batch18
    (by decide) (by decide) (by decide) (by decide)
  have h27 := Tally.join (k := 2049241) h18 batch27
    (by decide) (by decide) (by decide) (by decide)
  have h36 := Tally.join (k := 2552160) h27 batch36
    (by decide) (by decide) (by decide) (by decide)
  exact Tally.join (k := 3071152) h36 batch45
    (by decide) (by decide) (by decide) (by decide)

end ConductorDescent.NineMotion.Middle.Scan.Pages
