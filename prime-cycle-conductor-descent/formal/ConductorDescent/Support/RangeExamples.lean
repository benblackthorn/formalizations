module

public import ConductorDescent.Further.Range.Residues
public import ConductorDescent.Statements.RangeAgreement
public import Mathlib.Algebra.Group.TypeTags.Finite
import ConductorDescent.Support.InRange
import ConductorDescent.Support.Cycles.Lists
import ConductorDescent.Support.UniformLengths
import ConductorDescent.Interval.ListCycles
import ConductorDescent.Interval.Realization
import Mathlib.Tactic.NormNum.Prime

/-!
# The two possible signs tested separately

On ten sites both normalized rows are additive characters restricted to the
nonzero field elements. On twelve sites one positive row contains a complete
eleven-cycle and a further copy of one. Only the first test requires a pair.
-/

public section

namespace ConductorDescent.Examples

open Boundary Finset ConductorDescent.Interval
open scoped Classical

local notation "Ten" => (ZMod 11)ˣ
local notation "W" => residues 11

private theorem range_ten : LargeRange 143 11 (Fintype.card Ten) := by
  rw [ten_units]
  unfold LargeRange InPrimaryRange
  exact ⟨by decide, by norm_num, by decide, by decide, by decide⟩

/-- Exactly two cycles fit at the involution. -/
theorem two_at_ten :
    ∃ L, LagLists 143 W W L ∧ (L (-1)).length = 2 := by
  have h := range_slack Ten 143 11 range_ten W W residues_at_ten.1
  obtain ⟨L, l⟩ := h.2.2.2.2.2.2.2.1
  obtain ⟨_, lo, hi⟩ := h.2.2.2.2.2.2.2.2 L l (-1) (by decide)
  rw [ten_units] at hi
  exact ⟨L, l, by omega⟩

/-- The directed edge is present, but the two corrections leave it no extra cycle. -/
theorem capacity_at_ten :
    let S : Finset Ten := {1}
    let T : Finset Ten := {-1}
    (directedEdge S T (-1)).card = 1 ∧ costly W S T (-1) = 0 := by
  intro S T
  obtain ⟨L, l, len⟩ := two_at_ten
  have row := residues_at_ten.1.1
  have h := crossing_capacity Ten 143 11 range_ten W W row row L l 11 13 (by norm_num)
    (by norm_num) (by decide) (by decide) (by decide) S T (by decide)
    (by simp [S, CycleBlock]) (by simp [T, CycleBlock])
  have le := h.1 (-1) (by decide)
  exact ⟨by simp [directedEdge, S, T, filter_singleton], by omega⟩

/-- The chosen splitting of the completed row must use elevens. -/
theorem uniform_at_ten : RowLength 143 11 W := by
  have neg : rowSum W = -1 := residues_at_ten.2.1
  have row := residues_at_ten.1.1
  obtain ⟨U, split⟩ := (completed_cycles (p := 11) (by decide) range_ten.2.1
    (by rw [ten_units]; decide) row neg).decomposes
  have s : SignedPacking 143 W U := Or.inl ⟨neg, split⟩
  obtain ⟨L, l, _⟩ := two_at_ten
  obtain ⟨r, rp, rd, all⟩ :=
    uniform_row_lengths Ten 143 11 range_ten W W row row L l U s
  have dvd := (split.restrict_lengths (P := (· = r)) all).divides
  rw [card_rowBag, Fintype.card_option, ten_units] at dvd
  obtain rfl := (Nat.prime_dvd_prime_iff_eq rp (by norm_num : Nat.Prime 11)).mp dvd
  exact ⟨rp, rd, U, s, all⟩

/-- The lag condition identifies the lengths of two row splittings. -/
theorem equal_at_ten : ∃ r s, RowLength 143 r W ∧ RowLength 143 s W ∧ r = s := by
  obtain ⟨L, l, _⟩ := two_at_ten
  have row := residues_at_ten.1.1
  have h := common_length Ten 143 11 range_ten W W row row 11 11 uniform_at_ten uniform_at_ten
  exact ⟨11, 11, uniform_at_ten, uniform_at_ten, h.2 L l⟩

/-- Both sums are negative. Every cycle at the involution has length eleven. -/
theorem signs_at_ten :
    rowSum W = -1 ∧ ∃ L, LagLists 143 W W L ∧ (L (-1)).map Prod.fst = [11, 11] := by
  obtain ⟨L, l, len⟩ := two_at_ten
  have row := residues_at_ten.1.1
  have h := common_signs Ten 143 11 range_ten W W row row 11 uniform_at_ten uniform_at_ten L l
  have all := h.2.2 (-1) (by decide)
  obtain ⟨a, b, eq⟩ := List.length_eq_two.mp len
  rw [eq, List.forall_mem_cons, List.forall_mem_cons] at all
  exact ⟨h.1, L, l, by simp [eq, all.1, all.2.1]⟩

local notation "Twelve" => Multiplicative (ZMod 12)

/-- Taking eleventh powers leaves twelve ones. -/
theorem power_at_twelve :
    ∃ A : (Twelve → ℂ), IsRow 11 A ∧ rowSum A = 1 ∧ rowSum (fun x => A x ^ 11) = 12 := by
  let R : Fin 11 → ℂ := fun i => 1 * root 11 ^ i.val
  have size : Fintype.card Twelve = 12 := by rw [Fintype.card_multiplicative, ZMod.card]
  let e : Twelve ≃ Option (Fin 11) := Fintype.equivOfCardEq
    (by rw [size, Fintype.card_option, Fintype.card_fin])
  let A := completedRow R ∘ e
  have row : IsRow 11 A := by
    intro i
    change completedRow R (e i) ^ 11 = 1
    cases e i with
    | none => exact one_pow _
    | some j => exact (cycle_entry_power 11 1 j (by decide)).trans (one_pow _)
  have eq : rowBag A = 1 ::ₘ cycleBag 11 1 := by
    change rowBag (completedRow R ∘ e) = 1 ::ₘ rowBag R
    rw [← Assembly.completed, rowBag, ← Multiset.map_map, Multiset.map_univ_val_equiv]
    rfl
  have p : Nat.Prime 11 := by norm_num
  have one : rowSum A = 1 := by
    change (rowBag A).sum = 1
    rw [eq, Multiset.sum_cons, Boundary.cycle_sum p, add_zero]
  have range : LargeRange 11 11 (Fintype.card Twelve) := by
    rw [size]
    exact ⟨by decide, by norm_num, by decide, by decide, by unfold InPrimaryRange; decide⟩
  have s : SignedPacking 11 A [(11, 1)] :=
    Or.inr ⟨one, _, eq, by simp [Decomposes, p, roots]⟩
  have h := positive_power_test Twelve 11 11 range 11 p (dvd_refl _) A row one _ s (by simp)
  exact ⟨A, row, one, by rw [h.2.2.2.1]; norm_num⟩

end ConductorDescent.Examples
