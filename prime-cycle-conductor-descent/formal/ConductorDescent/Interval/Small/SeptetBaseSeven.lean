module

import ConductorDescent.Basic.ListIdentities
public import ConductorDescent.Interval.Small.SeptetBaseFive
import ConductorDescent.SmallNorm.LagProduct

/-!
# One or three base triangles beside a heptagon
-/

public section

namespace ConductorDescent.Interval.Small.Septet

open Boundary SmallNorm Finset Strict Time Further.Range
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G}


private theorem third {a b c : ℂ} (prod : a * b * c = 1) :
    (a = 1 ∧ b = 1 → c = 1) ∧ (a = 1 ∧ c = 1 → b = 1) ∧ (b = 1 ∧ c = 1 → a = 1) := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro ⟨h,j⟩ <;> simpa [h,j] using prod

theorem base_seven (hk : 0 < k) (lay : Layer 7 m A B) (pm : ¬7 ∣ m)
    (pair : (A,B) ∈ legendrePairs k G) (h : Lag k 7 (rowBag (correctedList A B t))) :
    powerCount m 1 (rowBag (correctedList A B t)) = 4 ∨
      powerCount m 1 (rowBag (correctedList A B t)) = 10 := by
  obtain ⟨_, a, _, b, _, c, _, d, hd, eq⟩ := h
  rw [show 10 - 7 = 3 by decide] at eq
  have bound := lay.powers t
  obtain ⟨ab, ac, bc⟩ := third (three_labels (lag_product hk pair.1 pair.2.1 t) bound eq)
  have low : 2 ≤ powerCount m 1 (rowBag (correctedList A B t)) := by rw [corrected_count]; omega
  rw [eq] at bound low ⊢
  have dp := bound d (by simp [cycle_origin (by decide : Nat.Prime 7)])
  simp only [powerCount_add, count_full (by decide : Nat.Prime 3) lay.1,
    uniform_block hk (by decide) pm hd dp (one_pow _)] at low ⊢
  split_ifs at low ⊢ <;> first | omega | tauto

end ConductorDescent.Interval.Small.Septet
