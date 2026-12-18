module

public import ConductorDescent.Statements.NineteenAgreements
import ConductorDescent.Support.Nineteen.SignTypes
import ConductorDescent.Support.Nineteen.CompanionTypes
import ConductorDescent.SmallNorm.BlockLabels
import ConductorDescent.Support.Cycles.PowerCap

/-!
# Power multiplicities and all ratio labels
-/

public section

namespace ConductorDescent.Statements

open Order19
open ConductorDescent.Interval renaming powerCount → countPower

open Boundary ConductorDescent.Interval Finset

private theorem all_ratios {A B : Row} {s : Finset ℂ}
    (h : ∀ t, powerImage 35 (rowBag (correctedList A B t)) ⊆ s) :
    ratioLabels A B ⊆ (s : Set ℂ) := by
  rintro z ⟨t,w,hw,rfl⟩
  exact h t (Multiset.mem_toFinset.mpr (Multiset.mem_map_of_mem _ hw))

/-- The three coincident pentagons force at least thirteen fifth-power agreements
in each corrected list. A split into one pentagon and five heptagons allows at
most ten. The two rows supply at most nine ratio labels. -/
theorem repeated_block_bounds_at_nineteen :
  (∀ k : ℕ, Odd k → 5 = k.minFac → ∀ X L, Decomposes k X L →
    (L.map Prod.fst).Perm [5,7,7,7,7,7] → countPower 5 1 X ≤ 10) ∧
  ∀ k : ℕ, Odd k → 5 = k.minFac → ∀ A B : Row,
    IsRow k A → IsRow k B → VanishingRow k A → ∀ S, DifferenceTriple S →
    ∀ a ∈ roots k, ThreePentagons S B a a a →
      15 ≤ countPower 5 (a ^ 5) (rowBag B) ∧
      (∀ t, 13 ≤ countPower 5 1 (rowBag (correctedList A B t))) ∧
      (cosets35 A).card ≤ 3 ∧ (cosets35 B).card ≤ 2 ∧ (ratioLabels A B).encard ≤ 9 := by
  constructor
  · intro k ho _ X L split h
    have top := split.packing.power_cap ho.pos.ne' (by decide : Nat.Prime 5) 1
    rw [h.length_eq,h.count_eq 5] at top
    simpa only [show [5,7,7,7,7,7].length + (5 - 1) * [5,7,7,7,7,7].count 5 = 10 by decide]
      using top
  intro k ho least A B hA hB van S hs a ha eq
  rw [ThreePentagons] at eq
  have fp : Nat.Prime 5 := by decide
  have sp : Nat.Prime 7 := by decide
  have many : 15 ≤ powerCount 5 (a ^ 5) (rowBag B) := by
    rw [eq,powerCount_add,powerCount_add,powerCount_add,powerCount_cycle fp]
    omega
  have left := (vanishing_iff.mp van).labels fp sp sp (by decide : 5 ∣ 35)
    (by decide) (by decide)
  have right : (powerImage 35 (rowBag B)).card ≤ 2 := by
    rw [eq]
    apply SmallNorm.extra_labels (p := 1) (by decide : 7 ∣ 35)
    apply card_le_one.mpr
    intro u hu v hv
    obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hu)
    obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hv)
    simp only [Multiset.mem_add,or_self] at hx hy
    change x ^ (5 * 7) = y ^ (5 * 7)
    rw [pow_mul,pow_mul,cycle_power fp hx,cycle_power fp hy]
  obtain ⟨s,cap,h⟩ := SmallNorm.all_lag_labels (A := A) (B := B) ho.pos hA hB left right
  rw [cosets35_eq,cosets35_eq]
  refine ⟨many,fun t => ?_,left,right,(Set.encard_le_encard (all_ratios h)).trans ?_⟩
  · have overlap := overlap_bound (A := B) ho.pos.ne' hB 5 (a ^ 5) t
    rw [size_time] at overlap
    rw [corrected_count]
    omega
  rw [Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast (show s.card ≤ 9 from cap)

theorem repeated_block_bounds_at_nineteen_statement : RepeatedBlockBoundsAtNineteen :=
  repeated_block_bounds_at_nineteen

end ConductorDescent.Statements
