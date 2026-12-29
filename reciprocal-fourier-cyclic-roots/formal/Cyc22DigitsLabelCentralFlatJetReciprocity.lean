module

public import Cyc22DigitsLabelCentralFlatJetApart
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Triples satisfying the coupled signed-point condition. -/
@[expose] def cBoard (Y : Keys) : Finset Keys := by
  classical
  exact trays.filter (Coupled (pick Y))

/-- Triples lying on a nontrivial row line. -/
@[expose] def rBoard (Y : Keys) : Finset Keys := by
  classical
  exact trays.filter (RowLine (pick Y))

/-- Row lower count of three or eighteen according to the centered cubic moment. -/
abbrev minimumR (Y : Keys) : ℤ := if cub (pick Y) = 0 then 3 else 18

variable {e : Bool} {p : F × F} {Y T : Keys}

theorem c_board_mem : T ∈ cBoard Y ↔ T ∈ trays ∧ Coupled (pick Y) T := by
  classical
  rw [cBoard,Finset.mem_filter]

theorem r_board_mem : T ∈ rBoard Y ↔ T ∈ trays ∧ RowLine (pick Y) T := by
  classical
  rw [rBoard,Finset.mem_filter]

theorem c_board (hp : p ∈ routings e) : cBoard (Sites (routed e p)) = cSheet e p := by
  ext T
  rw [c_board_mem,pick_frame hp,c_exact hp]

theorem r_include (hp : p ∈ routings e) : rSheet e p ⊆ rBoard (Sites (routed e p)) := by
  intro T ht
  rw [r_board_mem,pick_frame hp]
  exact r_sound hp ht

theorem r_min (hp : p ∈ routings e) :
    minimumR (Sites (routed e p)) = if e then 3 else 18 := by
  have hh : cub (routed e p) = 0 ↔ e = true :=
    frame_test p.1 (tilt_ne (routing hp)) e
  simp only [minimumR,pick_frame hp,hh]

theorem r_floor (Y : Keys) (hY : Y ∈ trays) : minimumR Y ≤ ((rBoard Y).card : ℤ) := by
  obtain ⟨y,⟨e,p,hp,rfl⟩,rfl⟩ := frame_exists hY
  have hh := Finset.card_le_card (r_include hp)
  rw [r_count hp] at hh
  rw [r_min hp]
  cases e <;> norm_num at hh ⊢ <;> omega

/-- The transpose is applied to ordered pairs of sets. Each
T is charged once, never once per way of ordering its sites. -/
theorem r_upper :
    (∑ Y ∈ trays, ((rBoard Y).card : ℤ)) ≤ ∑ Y ∈ trays, ((cBoard Y).card : ℤ) := by
  classical
  simp only [rBoard,cBoard,Finset.natCast_card_filter]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum (fun Y hY => Finset.sum_le_sum (fun T hT => ?_))
  by_cases hr : RowLine (pick Y) T
  · have hc : Coupled (pick T) Y := by
      rw [← (pick_spec hY).2]
      apply line_swap
      rw [(pick_spec hT).2]
      exact hr
    rw [ite_eq_left hr,ite_eq_left hc]
  · rw [ite_eq_right hr]
    split <;> decide

theorem c_total : (∑ Y ∈ trays, ((cBoard Y).card : ℤ)) = 2145 := by
  rw [← trays_split,Finset.sum_union batch_apart]
  let f : Keys → ℤ := fun Y => ((cBoard Y).card : ℤ)
  rw [batch_sum f true 15 (fun p hp => by unfold f; rw [c_board hp,c_count hp]; decide),
    batch_sum f false 12 (fun p hp => by unfold f; rw [c_board hp,c_count hp]; decide)]
  decide

theorem r_total : (∑ Y ∈ trays, minimumR Y) = 2145 := by
  rw [← trays_split,Finset.sum_union batch_apart]
  rw [batch_sum minimumR true 3 (fun p hp => by rw [r_min hp]; decide),
    batch_sum minimumR false 18 (fun p hp => by rw [r_min hp]; decide)]; decide

theorem r_sharp (Y : Keys) (hY : Y ∈ trays) : minimumR Y = ((rBoard Y).card : ℤ) := by
  have hh := Finset.sum_le_sum r_floor
  have hu := r_upper
  rw [c_total,← r_total] at hu
  have he := le_antisymm hh hu
  exact (Finset.sum_eq_sum_iff_of_le r_floor).mp he Y hY

/-- Exact inclusion by disjoint lower incidences and a
separately proved upper. No assumption about other lines. -/
theorem r_board (hp : p ∈ routings e) : rBoard (Sites (routed e p)) = rSheet e p := by
  symm
  apply Finset.eq_of_subset_of_card_le (r_include hp)
  have he := r_sharp _ (trays_mem.mpr (three_keys (route_clean hp)))
  rw [r_min hp] at he
  rw [r_count hp]
  cases e <;> norm_num at he ⊢ <;> omega

theorem r_exact (hp : p ∈ routings e) :
    T ∈ rSheet e p ↔ T ∈ trays ∧ RowLine (routed e p) T := by
  rw [← r_board hp,r_board_mem,pick_frame hp]

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
