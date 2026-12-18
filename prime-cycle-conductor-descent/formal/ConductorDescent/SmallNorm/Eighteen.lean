module

public import ConductorDescent.Statements.Pairs
public import Mathlib.Data.Nat.Prime.Defs
import ConductorDescent.SmallNorm.EighteenEleven
import ConductorDescent.SmallNorm.EighteenSupply
import ConductorDescent.SmallNorm.LargeBlock
import ConductorDescent.SmallNorm.SingleTail
import ConductorDescent.SmallNorm.Nonzero

/-!
# No zero sum at order eighteen

Projection by eleven excludes the partition seven plus eleven.
With a pentagon and a thirteen-cycle, projection requires sixteen
shifted thirteen-cycles. Even one exceeds the available fifth powers.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary Finset

universe u

variable {k : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
  {S : Finset (Fin 7)}

private theorem exclude_thirteen (ho : Odd k) (least : 5 = k.minFac) (sd : 7 ∣ k)
    (size : Fintype.card G = 18) (pair : (A, B) ∈ legendrePairs k G)
    (zero : rowSum A = 0) (first : Two k 5 13 (rowBag A))
    (second : EighteenLiteral k S (rowBag B) ∨ EighteenMarked k S (rowBag B)) : False := by
  classical
  have prime : Nat.Prime 13 := by decide
  have two := (partner ho.pos pair zero).2
  have energy : ((rowBag B).map (· ^ 13)).sum * star ((rowBag B).map (· ^ 13)).sum = 2 :=
    second.elim (fun h => h.power prime (by decide) two) (fun h => h.thirteen first.1 sd two)
  obtain ⟨many, values⟩ := large_block ho least size.le pair prime (by decide) first energy
  obtain ⟨t, ht⟩ := card_pos.mp (many.symm ▸ (by decide : 0 < 16))
  obtain ⟨ne, fifth⟩ := values t ht
  obtain ⟨mem, changed⟩ := mem_filter.mp ht
  obtain ⟨b, _, Y, form, rest⟩ :=
    block_residue ho least size.le pair prime (by decide) first t (mem_erase.mp mem).1
  obtain ⟨a, ha, eq, Z, _, tail⟩ := rest.resolve_left changed
  rw [eq] at ne fifth
  have sub : cycleBag 13 a ≤ rowBag (correctedList A B t) := by
    rw [form, tail]
    exact le_self_add.trans le_add_self
  exact exclude_shifted ho.pos pair.1 first (eighteen_supply ho.pos pair.2.1 second t)
    ha ne fifth sub

/-- Nonvanishing at order eighteen over every alphabet with least prime five. -/
theorem five_at_18 (ho : Odd k) (least : 5 = k.minFac) (size : Fintype.card G = 18)
    (pair : (A, B) ∈ legendrePairs k G) : rowSum A ≠ 0 := by
  intro zero
  obtain ⟨sd, first, a, ha, S, _, second⟩ := eighteen_rows ho least size pair zero
  have phased := phase_second ho.pos pair ha
  rcases first with h | h
  · exact exclude_thirteen ho least sd size phased zero h second
  exact exclude_eleven ho least sd size phased zero h second

end ConductorDescent.SmallNorm
