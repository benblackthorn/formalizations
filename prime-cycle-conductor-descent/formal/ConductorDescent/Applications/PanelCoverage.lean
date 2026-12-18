module

public import ConductorDescent.Applications.PanelJoin
public import ConductorDescent.Applications.PanelRange0
public import ConductorDescent.Applications.PanelRange2
public import ConductorDescent.Applications.PanelRange4
public import ConductorDescent.Applications.PanelRange6
public import ConductorDescent.Applications.PanelRange8
public import ConductorDescent.Applications.PanelRange10
public import ConductorDescent.Applications.PanelRange12

/-!
# The list of comparisons at four time columns

The occupied intervals are disjoint in the lower parity key.
Any counterexample at eight columns must therefore refine
some entry on each side of a common comparison in this list.
-/

public section

namespace ConductorDescent.Pentagon.Panels

open Parity


/-- All comparisons of parity parents after the inventory restrictions. -/
@[expose]
noncomputable def groups :=
  groups0 ++ groups1 ++ groups2 ++ groups3 ++ groups4 ++ groups5 ++ groups6 ++
  groups7 ++ groups8 ++ groups9 ++ groups10 ++ groups11 ++ groups12 ++ groups13

theorem coverage : Covers 0 158329674399744 reports.flatten groups := by
  have h := covered12.join covered13 (by decide) (by decide)
  have h := covered11.join h (by decide) (by decide)
  have h := covered10.join h (by decide) (by decide)
  have h := covered9.join h (by decide) (by decide)
  have h := covered8.join h (by decide) (by decide)
  have h := covered7.join h (by decide) (by decide)
  have h := covered6.join h (by decide) (by decide)
  have h := covered5.join h (by decide) (by decide)
  have h := covered4.join h (by decide) (by decide)
  have h := covered3.join h (by decide) (by decide)
  have h := covered2.join h (by decide) (by decide)
  have h := covered1.join h (by decide) (by decide)
  have h := covered0.join h (by decide) (by decide)
  have he :
      reports.getD 0 [] ++ reports.getD 1 [] ++ reports.getD 2 [] ++ reports.getD 3 [] ++
      reports.getD 4 [] ++ reports.getD 5 [] ++ reports.getD 6 [] ++ reports.getD 7 [] ++
      reports.getD 8 [] ++ reports.getD 9 [] ++ reports.getD 10 [] ++ reports.getD 11 [] ++
      reports.getD 12 [] ++ reports.getD 13 [] = reports.flatten := by decide +kernel
  rw [← he]
  simpa only [groups, List.append_assoc] using h

theorem exclusion (hn : ∀ g ∈ groups, ¬ Open g) : Exclusion False Restricted :=
  of_closed coverage hn

end ConductorDescent.Pentagon.Panels
