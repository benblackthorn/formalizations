module

public import Cyc22SquareTideOrbitTruth

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo
open GapTwo.LocalRoute
open scoped Classical

namespace Grading
namespace Regular

open Cyc22.LengthInterface
open Cyc22.Eleven.Fixture.Transport

namespace Tide

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon
open Keel Keel.Pair
open Hub.InColors.Gallery

namespace Coast
open Recovery
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- Centered tile pairs of sizes r and s with both tiles least in their orbits. -/
@[expose] def measured (r s : ℕ) : Finset Duel :=
  (centered r s).filter (fun T => Lead T.1 ∧ Lead T.2)

attribute [local irreducible] wheelSet sheet

private theorem sheet_mem {T B : Duel} :
    B∈sheet T ↔ B.1∈wheelSet T.1 ∧ B.2∈wheelSet T.2 := by
  rw [sheet,Finset.mem_product]

theorem expand_measured {q : ℂ} (hq : IsPrimitiveRoot q 22) (r s : ℕ) :
    centered r s=(measured r s).biUnion sheet := by
  ext T
  rw [Finset.mem_biUnion]
  constructor
  · intro m
    obtain ⟨P,f,u⟩ := first_exists T.1
    obtain ⟨Q,g,v⟩ := first_exists T.2
    have k : (P,Q)∈sheet T := sheet_mem.mpr ⟨wheel_reverse u,wheel_reverse v⟩
    exact ⟨(P,Q),Finset.mem_filter.mpr ⟨sheet_closed hq m k,f,g⟩,
      sheet_mem.mpr ⟨u,v⟩⟩
  · rintro ⟨B,b,h⟩
    exact sheet_closed hq (Finset.mem_filter.mp b).1 h

theorem disjoint_sheets (r s : ℕ) :
    (measured r s : Set Duel).PairwiseDisjoint sheet := by
  intro A a B b n
  change A∈measured r s at a
  change B∈measured r s at b
  unfold measured at a b
  apply Finset.disjoint_left.mpr
  intro T f g
  obtain ⟨_,x,y⟩ := Finset.mem_filter.mp a
  obtain ⟨_,u,v⟩ := Finset.mem_filter.mp b
  obtain ⟨l,h⟩ := sheet_mem.mp f
  obtain ⟨j,k⟩ := sheet_mem.mp g
  exact n (Prod.ext (unique_lead x u l j) (unique_lead y v h k))

/-- The number of tile pairs obtained by dilating the two tiles independently. -/
@[expose] def price (T : Duel) : ℕ := (wheelSet T.1).card * (wheelSet T.2).card

theorem measured_total {q : ℂ} (hq : IsPrimitiveRoot q 22) (r s : ℕ) :
    (centered r s).card=∑ T∈measured r s,price T := by
  rw [expand_measured hq,Finset.card_biUnion (disjoint_sheets r s)]
  apply Finset.sum_congr rfl
  intro T _
  rw [sheet, Finset.card_product, price]

theorem slab_total {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {r s : ℕ} (lo : 0<r) (ord : r<s) (hi : s≤5) :
    (slab q r s).card=(242*(highBits s).card)*(∑ T∈measured r s,price T) := by
  rw [slab_centered hq lo ord hi,measured_total hq]

end Coast
end Tide
end Regular
end Grading
end Cyc22.Rect
