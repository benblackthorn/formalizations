module

public import ConductorDescent.Interval.Upper.TwoPrimes
public import ConductorDescent.SmallNorm.Rectangles
import Mathlib.Tactic.FinCases

/-!
# An index for every letter, including the possible singleton
-/

public section

namespace ConductorDescent.Interval.Upper

open Boundary Further.Range

universe u

variable {k p r q h j : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
  {X Y : Multiset ℂ}

open Finset
open scoped Classical

variable {z : ℂ}
  {w : Triple k A} {v : Triple k B}

open SmallNorm

namespace Triple

variable (w : Triple k A)

/-- Represent the singleton as a partial eleven-cycle. For a negative
sum this fourth block is empty. -/
@[expose]
def sizes : Fin 4 → ℕ := ![w.q, w.r, w.s, 11]

/-- The three cycle phases and the value one for the possible singleton. -/
@[expose]
noncomputable def phases : Fin 4 → ℂ := ![w.a, w.c, w.d, 1]

theorem partial_block (hk : k ≠ 0) (i : Fin 3) :
    PartialBlock (w.width i) (w.phase i) (w.part i) := by
  obtain ⟨pr, _, ha, sub, _⟩ := w.facts i
  have h := full_block pr (letter_ne_zero hk ha)
  exact ⟨Multiset.nodup_of_le sub h.1, fun x hx => h.2 x (Multiset.mem_of_le sub hx)⟩

theorem part_le (i : Fin 3) : w.part i ≤ rowBag A := by
  obtain ⟨u⟩ := locate w
  rw [← u.values]
  exact Multiset.map_le_map (val_le_iff.mpr (subset_univ _))

theorem index (hk : k ≠ 0) (two : w.TwoPrimes) :
    Nonempty (IndexedBlocks 143 A w.sizes w.phases) := by
  let X := ![w.part 0, w.part 1, w.part 2, w.remainder]
  refine index_blocks ?_ ?_ ?_ X ?_ ?_
  · intro i
    fin_cases i
    exacts [w.qp, w.rp, w.sp, (by decide : Nat.Prime 11)]
  · have dv (i : Fin 3) : w.width i ∣ 143 := by rcases two i with e | e <;> rw [e] <;> decide
    intro i
    fin_cases i
    exacts [dv 0, dv 1, dv 2, (by decide : 11 ∣ 143)]
  · intro i
    fin_cases i
    exacts [letter_ne_zero hk w.ha, letter_ne_zero hk w.hc, letter_ne_zero hk w.hd, one_ne_zero]
  · intro i
    fin_cases i
    · exact w.partial_block hk 0
    · exact w.partial_block hk 1
    · exact w.partial_block hk 2
    change PartialBlock 11 1 w.remainder
    unfold remainder
    split <;> simp [PartialBlock]
  rw [Fin.sum_univ_four, add_assoc, add_assoc]
  exact w.partition

end Triple

end ConductorDescent.Interval.Upper
