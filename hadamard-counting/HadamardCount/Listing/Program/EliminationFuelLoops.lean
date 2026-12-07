/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Listing.Program.EliminationFuel
public import HadamardCount.Listing.Program.EliminationCertificate

/-!
# Fuel bounds for Bareiss elimination

Fuel bounds, each with an explicit allowance, for the steps of Bareiss elimination: a grid
of at most `2m^2` cells (`gridCharge`), an input load (five units), one pivot step of the
condensation (`pivotCharge`) and the whole condensation (`schurCharge`), one Gauss-Jordan
step (`gaussJordanCharge`), and the whole of `propose` (`proposeCharge`).
-/

public section

namespace HadamardCount.Listing.Elimination

/-- Maximum number `2 * m * m` of entries in an `m`-bounded grid. -/
@[expose] def cells (m : ℕ) := 2*m*m
/-- Fuel bound for filling a grid of at most `cells m` cells when each cell costs at most `t`. -/
@[expose] def gridCharge (m t : ℕ) := 3+cells m*(3+t+cells m+4)
theorem gridCost {m b r c t : ℕ} (f : ℕ → ℕ → FuelM (Word b))
    (hr : r≤m) (hc : c≤2*m) (hf : ∀ i j, HasCost (f i j) t) :
    HasCost (grid (m:=m) r c f) (gridCharge m t) := by
  apply (grid_cost r c t f hf).mono
  have hcell : r*c ≤ cells m := by unfold cells; exact (Nat.mul_le_mul hr hc).trans_eq (by ring)
  unfold gridCharge
  gcongr

theorem input_cost {m b : ℕ} (G : ZMat m m) (i j : ℕ) :
    HasCost (inputWord (b:=b) G i j) 5 := by
  unfold inputWord
  split
  · split
    · exact instr_cost _ _
    · exact fail_cost.mono (by decide)
  · exact fail_cost.mono (by decide)

theorem checkP_cost (P : Prop) [Decidable P] : HasCost (checkP P) 2 := instr_cost _ _
theorem read_cost {m b : ℕ} (A : Grid m b) (i j : ℕ) : HasCost (A.read i j) 5 := instr_cost _ _

/-- Fuel bound for the positive-pivot branch of `selectOne`. -/
@[expose] def pivotTail (m : ℕ) := 2+(m+4+gridCharge m 27)
/-- Fuel bound for one condensation step `selectOne`. -/
@[expose] def pivotCharge (m : ℕ) := 2+(5+(4+pivotTail m))
/-- Fuel bound for the full condensation phase `select`. -/
@[expose] def schurCharge (m : ℕ) := gridCharge m 5 + (m*(3+pivotCharge m)+0)

theorem selectOne_cost {m b : ℕ} (n k : ℕ) (s : Schur m b) :
    HasCost (selectOne n k s) (pivotCharge m) := by
  unfold selectOne pivotCharge
  apply bind_cost (checkP_cost _)
  intro hk
  apply bind_cost (read_cost ..)
  intro p
  apply bind_cost (instr_cost _ _)
  intro sg
  cases sg with
  | lt => exact fail_cost.mono (by unfold pivotTail; omega)
  | eq => exact (pure_cost _).mono (Nat.zero_le _)
  | gt =>
    unfold pivotTail
    apply bind_cost (checkP_cost _)
    intro h
    have hs : s.pivots.size≤m := h.down.2.le
    apply bind_cost ((instr_cost _ _).mono (Nat.add_le_add_right hs 4))
    intro xs
    apply HasCost.mono (bind_cost (gridCost (m:=m) _ le_rfl (by omega) (fun i j =>
      bind_cost (read_cost ..) (fun x => bind_cost (read_cost ..) (fun a =>
      bind_cost (read_cost ..) (fun c => instr_cost _ 12))))) (fun _ => pure_cost _))
    exact le_rfl

theorem select_cost {m b : ℕ} (n : ℕ) (G : ZMat m m) :
    HasCost (select (b:=b) n G) (schurCharge m) := by
  unfold select schurCharge
  apply bind_cost (gridCost _ le_rfl (by omega) (input_cost G))
  intro A
  exact bind_cost (loop_cost _ _ (fun k s => selectOne_cost n k s) m _) (fun _ => pure_cost _)

/-- Fuel bound for one Gauss-Jordan step `gaussJordanStep`. -/
@[expose] def gaussJordanCharge (m : ℕ) := 5+(2+(gridCharge m 30+0))
theorem gaussJordan_cost {m b : ℕ} (r k : ℕ) (hr : r≤m) (u : Grid m b × Word b) :
    HasCost (gaussJordanStep r k u) (gaussJordanCharge m) := by
  unfold gaussJordanStep gaussJordanCharge
  apply bind_cost (read_cost ..)
  intro p
  apply bind_cost (checkP_cost _)
  intro _
  apply bind_cost (gridCost _ hr (by omega) ?_)
  · intro _; exact pure_cost _
  · intro i j
    unfold gaussJordanCell
    apply bind_cost (d:=27) (instr_cost _ 3)
    rintro ⟨a,c⟩
    cases a <;> cases c <;> dsimp only
    · exact bind_cost (read_cost ..) (fun x => bind_cost (read_cost ..) (fun y =>
          bind_cost (read_cost ..) (fun z => instr_cost _ 12)))
    · exact (pure_cost _).mono (Nat.zero_le _)
    · exact (read_cost ..).mono (by decide)
    · exact (read_cost ..).mono (by decide)

/-- Fuel bound for the Gauss-Jordan loop and coefficient extraction in `proposeFromRows`. -/
@[expose] def tailCharge (m : ℕ) := m*(3+gaussJordanCharge m)+(cells m*(10+cells m+4)+0)
/-- Fuel bound for the entire proposal computation `propose`. -/
@[expose] def proposeCharge (m : ℕ) := schurCharge m+(2+(gridCharge m 13+tailCharge m))

theorem propose_cost {m : ℕ} (b n : ℕ) (G : ZMat m m) :
    HasCost (propose b n G) (proposeCharge m) := by
  unfold propose Bareiss.proposeFromRows proposeCharge
  apply bind_cost (select_cost n G)
  intro rows
  apply bind_cost (checkP_cost _)
  intro hr
  dsimp only
  have h := hr.down.1
  apply bind_cost (gridCost _ h (by omega) ?_)
  · intro A
    unfold tailCharge
    apply bind_cost ((loop_cost _ _ (fun k s => gaussJordan_cost rows.size k h s) rows.size _).mono
      (Nat.mul_le_mul_right _ h))
    intro Y
    apply bind_cost
    · apply (fill_cost _ 10 ?_ (m*rows.size)).mono
      · have hcell : m*rows.size≤cells m := by
          unfold cells; have := Nat.mul_le_mul_left m h; nlinarith
        gcongr
      · intro off
        unfold Bareiss.GaussJordan.finalWord
        exact bind_cost (instr_cost _ 4) (fun ij => bind_cost (instr_cost _ 1) (fun col =>
          read_cost ..))
    · intro _; exact pure_cost _
  · intro i j
    unfold Bareiss.GaussJordan.initialWord
    apply bind_cost (d:=11) (instr_cost _ 2)
    intro ri
    apply bind_cost (d:=7) (instr_cost _ 4)
    rintro ⟨a,c⟩
    cases a <;> dsimp only
    · exact (input_cost G ..).mono (by decide)
    · exact bind_cost (instr_cost _ 2) (fun rj => input_cost G ..)

end HadamardCount.Listing.Elimination
