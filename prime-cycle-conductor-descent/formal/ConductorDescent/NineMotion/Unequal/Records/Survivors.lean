module

public import ConductorDescent.NineMotion.Unequal.Records.Roster
public import ConductorDescent.NineMotion.Unequal.Records.Test0
public import ConductorDescent.NineMotion.Unequal.Records.Test1
public import ConductorDescent.NineMotion.Unequal.Records.Test2
public import ConductorDescent.NineMotion.Unequal.Records.Test3
public import ConductorDescent.NineMotion.Unequal.Records.Test4
public import ConductorDescent.NineMotion.Unequal.Records.Test5
public import ConductorDescent.NineMotion.Unequal.Records.Test6

/-!
# The list of 1,381 surviving positions

All seven pages consist of valid, distinct records. Their total
size meets the upper bound for the whole family.
-/

public section

namespace ConductorDescent.NineMotion.Unequal

open Twin renaming Triple → Record

/-- Pages and their retained prefix lengths. -/
@[expose]
def pages : Pages :=
  [(page0, 99), (page1, 288), (page2, 206), (page3, 180),
    (page4, 155), (page5, 405), (page6, 48)]

private theorem cover0 : Covered pages 0 30975 124377 := by
  apply covered_page page0_checked
  exact List.mem_cons_self

private theorem cover1 : Covered pages 30976 208895 125291 := by
  apply covered_page page1_checked
  unfold pages
  iterate 1 apply List.mem_cons_of_mem
  exact List.mem_cons_self

private theorem cover2 : Covered pages 208896 4458624 122111 := by
  apply covered_page page2_checked
  unfold pages
  iterate 2 apply List.mem_cons_of_mem
  exact List.mem_cons_self

private theorem cover3 : Covered pages 4458625 33561599 120441 := by
  apply covered_page page3_checked
  unfold pages
  iterate 3 apply List.mem_cons_of_mem
  exact List.mem_cons_self

private theorem cover4 : Covered pages 33561600 120586239 122554 := by
  apply covered_page page4_checked
  unfold pages
  iterate 4 apply List.mem_cons_of_mem
  exact List.mem_cons_self

private theorem cover5 : Covered pages 120586240 335544330 117775 := by
  apply covered_page page5_checked
  unfold pages
  iterate 5 apply List.mem_cons_of_mem
  exact List.mem_cons_self

private theorem cover6 : Covered pages 335544331 536870911 103994 := by
  apply covered_page page6_checked
  unfold pages
  iterate 6 apply List.mem_cons_of_mem
  exact List.mem_cons_self

private theorem all_pages : Covered pages 0 536870911 836543 := by
  have h1 := cover0.merge cover1 (by decide) (by decide)
  have h2 := h1.merge cover2 (by decide) (by decide)
  have h3 := h2.merge cover3 (by decide) (by decide)
  have h4 := h3.merge cover4 (by decide) (by decide)
  have h5 := h4.merge cover5 (by decide) (by decide)
  have h6 := h5.merge cover6 (by decide) (by decide)
  exact h6

theorem survivors {x : Record} (h : Valid x)
    (hs : mass x.2.1 x.2.2 ≤ limit x.2.2) :
    ∃ i < 1381, result pages i = x.2 :=
  all_pages.complete h hs

end ConductorDescent.NineMotion.Unequal
