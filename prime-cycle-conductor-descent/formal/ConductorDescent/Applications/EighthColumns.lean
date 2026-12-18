module

public import ConductorDescent.Applications.EighthLookup
public import ConductorDescent.Applications.EighthSums
public import ConductorDescent.Applications.QuarterRelative

/-!
# Reading the four contributions of one row

At resolution eight each time residue has three entries.
The two children of a quarter column therefore give one
of the mask scores. Add the four terms in their time order.
-/

public section

namespace ConductorDescent.Pentagon.Eighth

open Quarter

/-- The four pool numbers in quarter-column order. -/
@[expose]
def types (F : Frame 5 4) :=
  [rank (encode (F 0)), rank (encode (F 1)), rank (encode (F 2)), rank (encode (F 3))]

variable {A : Frame 5 8}

private theorem term (h : Sized A) (i : ZMod 4)
    (hr : rank (encode (parent (m := 4) A i)) ≠ 0) :
    Attains [rank (encode (parent (m := 4) A i))]
      (scalar evenWeight (signal (m := 4) A i.val) (signal (m := 4) A i.val)) := by
  obtain ⟨m,hm,he⟩ := mask_value (h i.val) (h (i.val + ↑(4 : ℕ)))
  unfold signal
  rw [he]
  exact Attains.one (member hr hm)

theorem contributions (h : Sized A) (hr : 0 ∉ types (parent (m := 4) A)) :
    Attains (types (parent (m := 4) A)) (∑ j ∈ Finset.range 4,
      scalar evenWeight (signal (m := 4) A j) (signal (m := 4) A j)) := by
  simp only [types, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  have h0 := term h 0 (Ne.symm hr.1)
  have h1 := term h 1 (Ne.symm hr.2.1)
  have h2 := term h 2 (Ne.symm hr.2.2.1)
  have h3 := term h 3 (Ne.symm hr.2.2.2)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  exact ((h0.append h1).append h2).append h3

theorem necessary {F G : Frame 5 4} (h : Extends F G) (hr : 0 ∉ types F ++ types G) :
    Attains (types F ++ types G) (target : Value) := by
  obtain ⟨_,A,B,hm,rfl,rfl⟩ := h
  rw [List.mem_append, not_or] at hr
  rw [target_eq, ← combined (m := 4) even_balanced hm.linked]
  exact (contributions hm.left.size hr.1).append (contributions hm.right.size hr.2)

end ConductorDescent.Pentagon.Eighth
