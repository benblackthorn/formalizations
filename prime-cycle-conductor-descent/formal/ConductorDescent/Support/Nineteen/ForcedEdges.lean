module

public import ConductorDescent.Support.Nineteen.MinimumEdges
import ConductorDescent.Support.Nineteen.SignTypes
import ConductorDescent.Interval.NineteenBands
import ConductorDescent.Interval.NineteenShared
import ConductorDescent.SmallNorm.FiveLengths

/-!
# A second band away from the long subgroup
-/

public section

namespace ConductorDescent.Statements

open Order19 Boundary
open scoped Classical

namespace Order19

open ConductorDescent.Interval.Nineteen (Pair Major ordinary axis opposite)
open Finset

variable {k q : ℕ} {A B : Row} {R : Lags}

theorem Display.directed (H : Display A B) (pair : Pair k A B) (q : ℕ) :
    directedOn H q =
      ((H.physical pair).bearing (ordinary (H.physical pair).support q)).card := by
  unfold directedOn Interval.Nineteen.Display.bearing
  refine congrArg Finset.card (Finset.ext ?_)
  intro e
  rw [mem_filter,mem_filter,Interval.Nineteen.in_ordinary,H.ratio pair]
  apply and_congr_right
  intro he
  have mem : label H e ∈ (H.physical pair).support := by
    rw [H.labels]
    exact mem_insert_of_mem (mem_image_of_mem _ he)
  exact ⟨fun h => ⟨h.1,mem,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩

theorem Display.off_axis (H : Display A B) (pair : Pair k A B)
    (lags : InverseLags k A B R) (long : LongPrime R q)
    (miss : ¬ ∀ t, ∀ c ∈ R t, 5 < c.1 → SubgroupCycle c) : directedOn H q ≤ 12 := by
  push Not at miss
  obtain ⟨t,c,hc,above,notBase⟩ := miss
  have spl := lags.2.1 t (lags.nonempty hc)
  have seven : c.1 = 7 := by
    by_cases high : 11 ≤ c.1
    · have full := (H.long_labels pair lags hc high).2
      exfalso
      apply notBase
      intro w hw
      have mem : w ^ 5 ∈ (fun z : ℂ => z ^ 5) '' {z | z ∈ cycleBag c.1 c.2} :=
        ⟨w,hw,rfl⟩
      rw [full] at mem
      exact mem
    have := SmallNorm.prime_to_sixteen (spl.1 c hc).1 (by omega) (by omega)
    omega
  let D := H.physical pair
  let T := powerImage 5 (cycleBag c.1 c.2)
  have block : Interval.Time.Band D.support 7 T := seven ▸ H.band pair lags hc above
  have inv := D.inverse_band block
  have diff : T ≠ opposite T := by
    intro eq
    apply notBase
    intro w hw
    have mem : w ^ 5 ∈ T :=
      Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr ⟨w,hw,rfl⟩)
    rw [D.symmetric_axis block (by decide) eq] at mem
    rw [seven]
    exact (mem_filter.mp mem).2
  have big := H.major pair lags long
  let U := D.support \ axis D.support q
  have high : 12 ≤ U.card := by
    have sub := union_subset
      (sdiff_subset_sdiff block.1 (Subset.refl (axis D.support q)))
      (sdiff_subset_sdiff inv.1 (Subset.refl (axis D.support q)))
    have n := card_le_card sub
    rw [card_union_of_disjoint (Major.separate block inv diff _)] at n
    exact (Nat.add_le_add (big.outside block) (big.outside inv)).trans n
  have ne : (1 : ℂ) ∉ U := fun h =>
    (mem_sdiff.mp h).2 (mem_filter.mpr ⟨mem_insert_self _ _,one_pow _⟩)
  have lower := high.trans ((card_le_card (D.cover (S := U) sdiff_subset ne)).trans
    card_image_le)
  have dis : Disjoint (ordinary D.support q) U :=
    disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 (mem_erase.mp a).2
  have total := D.separate dis
  rw [H.directed pair]
  change (D.bearing (ordinary D.support q)).card ≤ 12
  omega

end Order19

/-- The label count forces at least three qualifying classes. The two bounds on
the directed edge count are twice the bounds seven and six on unordered edges. -/
theorem forced_edges_at_nineteen :
  ∀ (k : ℕ), Odd k → 5 = k.minFac → ∀ A B : Row, (A, B) ∈ legendrePairs k Time →
    ∀ (H : Display A B) (R : Lags), InverseLags k A B R → ∀ q, LongPrime R q →
      let allBase := ∀ t, ∀ c ∈ R t, 5 < c.1 → SubgroupCycle c
      (allBase → directedOn H q ≤ 14) ∧ (¬ allBase → directedOn H q ≤ 12) ∧
      3 ≤ (singleClasses H R q).card := by
  intro k ho least A B h H R lags q long allBase
  have pair : Interval.Nineteen.Pair k A B := ⟨ho,least,size_time,h⟩
  refine ⟨fun _ => ?_,H.off_axis pair lags long,H.minimum pair lags long⟩
  rw [H.directed pair]
  exact (H.major pair lags long).edge_cap

theorem forced_edges_at_nineteen_statement : ForcedEdgesAtNineteen :=
  forced_edges_at_nineteen

end ConductorDescent.Statements
