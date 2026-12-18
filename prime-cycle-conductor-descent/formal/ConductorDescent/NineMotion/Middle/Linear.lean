module

public import ConductorDescent.NineMotion.Middle.Costs

/-!
# Evaluating the cost of many skew words at once

Each input field records a word in its low 28 bits. Compute
the fourteen absolute linear forms first. Both the total
and the individual bounds reuse these values.
-/

public section

namespace ConductorDescent.NineMotion.Middle.Scan

open Finset Pentagon.Binary OddCatalog Lanes

section

variable (n w z : ℕ)

/-- Word in entry r of the input. -/
@[expose] def item (w z r : ℕ) : ℕ := cell w z 28 r

/-- One column of the skew words. -/
@[expose] def column (i : ℕ) : ℤ := small (fun j =>
  (cut n w z (2*place j) 2 : ℤ) - stripe n w) i

/-- Absolute value of coordinate i in each skew word. -/
@[expose] def sizes (i : ℕ) : ℤ :=
  small (fun j => magnitude n w (column n w z j)) i

/-- Absolute value of the linear test at lag j in each field. -/
@[expose] def costs (j : ℕ) : ℤ := small (fun y =>
  magnitude n w (addUp (fun i => alt (lag y) i * column n w z i) 14)) j

/-- Sum of the fourteen packed costs. -/
@[expose] def billAll := addUp (costs n w z) 14

/-- Combine the packed costs using multiplier row i. -/
@[expose] def charge (i : ℕ) := small (fun x =>
  addUp (fun j => multiplier x j * costs n w z j) 14) i

end

variable {n w i j : ℕ}

theorem item_lt (w z r : ℕ) : item w z r < 2^28 := cell_lt _ _ _ _

theorem place_bound (hi : i < 14) : 2*place i + 2 ≤ 28 := by
  rw [place]
  split <;> omega

theorem column_word (hw : 32 ≤ w) (z : ℕ) (hi : i < 14) :
    column n w z i = word n w (fun r => slope (item w z r) i) := by
  rw [column,small_eq,cut_word (show 0<w by omega) _ _ (by omega),
    stripe_word _ (by omega),minus]
  apply word_congr
  intro r _
  rw [slope,item,slice_cell _ (place_bound hi)]

theorem sizes_word (hw : 32 ≤ w) (z : ℕ) (hi : i < 14) :
    sizes n w z i = word n w (fun r => |slope (item w z r) i|) := by
  rw [sizes,small_eq,column_word hw _ hi]
  apply magnitude_word (by omega)
  intro r _
  dsimp only
  have := slope_range (item w z r) i
  have := wide hw
  omega

theorem costs_word (hw : 32 ≤ w) (z : ℕ) (hj : j < 14) :
    costs n w z j = word n w (fun r => due (item w z r) j) := by
  have he (i) (hi : i ∈ range 14) :
      alt (lag j) i * column n w z i =
        word n w (fun r => slope (item w z r) i * alt (lag j) i) := by
    rw [column_word hw _ (mem_range.mp hi),times]
    exact word_congr fun _ _ => mul_comm _ _
  rw [costs,small_eq,addUp_sum,sum_congr rfl he,Lanes.total]
  apply magnitude_word (by omega)
  intro r _
  dsimp only
  have ht := (due_range (item w z r) hj).2
  rw [due,abs_le] at ht
  have := wide hw
  omega

theorem bill_word (hw : 32 ≤ w) (z : ℕ) :
    billAll n w z = word n w (fun r => sumDue (item w z r)) := by
  rw [billAll,addUp_sum,sum_congr rfl (fun j hj =>
    costs_word (n := n) hw z (mem_range.mp hj)),Lanes.total]
  rfl

theorem charge_word (hw : 32 ≤ w) (z : ℕ) (i : ℕ) :
    charge n w z i = word n w (fun r => tagDue (item w z r) i) := by
  have he (j) (hj : j ∈ range 14) :
      multiplier i j * costs n w z j =
        word n w (fun r => multiplier i j * due (item w z r) j) := by
    rw [costs_word hw z (mem_range.mp hj),times]
  rw [charge,small_eq,addUp_sum,sum_congr rfl he,Lanes.total]
  rfl

end ConductorDescent.NineMotion.Middle.Scan
