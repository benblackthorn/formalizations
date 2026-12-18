module

import ConductorDescent.SmallNorm.TernaryBatch0
import ConductorDescent.SmallNorm.TernaryBatch1
import ConductorDescent.SmallNorm.TernaryBatch2
import ConductorDescent.SmallNorm.TernaryBatch3
import ConductorDescent.SmallNorm.TernaryBatch4
public import ConductorDescent.SmallNorm.TernaryBatch5

/-!
# All 1,480 readings satisfy the role tests
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

theorem batch401To1057 : block 401 656 = true :=
  @block_join 401 389 267 batch401To790 batch790To1057

theorem batch0To1057 : block 0 1057 = true :=
  @block_join 0 401 656 batch0To401 batch401To1057

theorem batch1220To1480 : block 1220 260 = true :=
  @block_join 1220 106 154 batch1220To1326 batch1326To1480

theorem batch1057To1480 : block 1057 423 = true :=
  @block_join 1057 163 260 batch1057To1220 batch1220To1480

theorem batch0To1480 : block 0 1480 = true :=
  @block_join 0 1057 423 batch0To1057 batch1057To1480

theorem catalogue_checked (i : Fin 1480) : (catalogue i.val).passes :=
  block_mem batch0To1480 (Nat.zero_le _) i.isLt

theorem Item.valid {x : Item} (h : x.retained = true) : x.passes := by
  obtain ⟨i, rfl⟩ := Item.mem h
  exact catalogue_checked i

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
