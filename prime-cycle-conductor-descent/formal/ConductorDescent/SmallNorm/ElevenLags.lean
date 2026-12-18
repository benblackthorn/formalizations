module

public import ConductorDescent.SmallNorm.CycleLengths
public import ConductorDescent.Statements.Cycles
import ConductorDescent.SmallNorm.ElevenStats
import ConductorDescent.SmallNorm.Forty
import ConductorDescent.SmallNorm.PowerPeriods
import ConductorDescent.Applications.SeparatedProducts
import ConductorDescent.Interval.ListCycles

/-!
# Directed crossings between the seven and the eleven

Every site in the first block gives either an internal product or a
crossing to the second block. Applying the same count in the opposite
direction gives the two lower bounds for the projection test.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary ConductorDescent.Interval Finset

universe u

variable {k p : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
  {S T : Finset G}

private theorem internal_or_crossing [DecidableEq G] (hk : 0 < k) (row : IsRow k A)
    (cover : S ∪ T = univ) (first : PrimeBlock A p S) (B : G → ℂ) (t : G) :
    S.card + 2 ≤ powerCount p 1 (rowBag (correctedList A B t)) +
      (((S ×ˢ T).filter fun z => z.1⁻¹ * z.2 = t).filter
        fun z => directedProduct A z ∈ rowBag (correctedList A B t)).card := by
  let inner := S.filter fun x => x * t ∈ S
  let outer := S.filter fun x => x * t ∉ S
  have count : inner.card + outer.card = S.card := card_filter_add_card_filter_not _
  have inside : inner.card ≤ powerCount p 1 (products t A) := by
    rw [power_matches hk row]
    apply card_le_card
    intro x hx
    obtain ⟨mem, hit⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_univ _, first.same _ mem _ hit⟩
  have outside : outer.card ≤ (((S ×ˢ T).filter fun z => z.1⁻¹ * z.2 = t).filter
      fun z => directedProduct A z ∈ rowBag (correctedList A B t)).card := by
    refine card_le_card_of_injOn (fun x => (x, x * t)) ?_
      (fun _ _ _ _ eq => congrArg Prod.fst eq)
    intro x hx
    obtain ⟨mem, miss⟩ := mem_filter.mp hx
    have hit := (mem_union.mp (show x * t ∈ S ∪ T by rw [cover]; exact mem_univ _)).resolve_left
      miss
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem, hit⟩, inv_mul_cancel_left _ _⟩,
      Multiset.mem_map.mpr ⟨.inl (some x), mem_univ_val _, rfl⟩⟩
  rw [corrected_count]
  omega

/-- A first row of lengths seven and eleven forces the projection by
eleven of each corrected nonidentity lag to have sum eleven. -/
theorem eleven_lag (ho : Odd k) (least : 5 = k.minFac) (size : Fintype.card G = 18)
    (pair : (A, B) ∈ legendrePairs k G) (first : Two k 7 11 (rowBag A))
    (t : G) (ne : t ≠ 1) :
    ((rowBag (correctedList A B t)).map (· ^ 11)).sum = 11 := by
  classical
  obtain ⟨_, _, a, ha, b, hb, form⟩ := first
  have sp : Nat.Prime 7 := by decide
  have ep : Nat.Prime 11 := by decide
  obtain ⟨S, T, dis, l, r, small, big⟩ := prime_blocks sp ep
    (letter_ne_zero ho.pos.ne' ha) (letter_ne_zero ho.pos.ne' hb) form.ge
  have cover : S ∪ T = univ := eq_of_subset_of_card_le (subset_univ _) (by
    rw [card_univ, size, card_union_of_disjoint dis, small, big])
  have nz (x : G) := letter_ne_zero ho.pos.ne' (pair.1 x)
  have left := internal_or_crossing ho.pos (A := A) pair.1 cover l B t
  have right := internal_or_crossing ho.pos (A := A) pair.1
    ((union_comm T S).trans cover) r B t
  rw [small] at left
  rw [big] at right
  exact eleven_projection ho least (five_lags ho least (by omega) pair t ne)
    (by rw [corrected_length, size]) _ _ (directedProduct A)
    (fun _ rp => one_crossing nz sp ep (by decide) rp l r t)
    (fun _ rp => one_crossing nz ep sp (by decide) rp r l t) left right

end ConductorDescent.SmallNorm
