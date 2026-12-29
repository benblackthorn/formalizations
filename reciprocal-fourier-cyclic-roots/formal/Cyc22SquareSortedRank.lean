module

public import Cyc22SquareTieRank
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Matrix.Rank

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

theorem split_numbers (U : Shore) :
    majority U + bandMinority U = U.card ∧ bandMinority U ≤ majority U ∧
      doubles U ≤ bandMinority U := by
  have h := majority_doubles U
  have h₀ := key_total U
  have h₁ := key_majority U
  unfold bandMinority
  omega

private theorem pick_counts {U : Shore} {x y : ℕ}
    (hx : x ≤ (keys U 0).card) (hy : y ≤ (keys U 1).card) :
    ∃ W ⊆ U, W.card = x+y ∧ majority W = max x y := by
  obtain ⟨X,hX,hx'⟩ := Finset.exists_subset_card_eq hx
  obtain ⟨Y,hY,hy'⟩ := Finset.exists_subset_card_eq hy
  obtain ⟨W,hW,h₀,h₁⟩ := restrict_keys hX hY
  refine ⟨W,hW,?_⟩
  rw [← key_majority W,← key_total W,h₀,h₁,hx',hy']
  exact ⟨rfl,rfl⟩

/-- Select labels on this shore in its own parity order. -/
theorem pick_sorted {U : Shore} {x y : ℕ} (hyx : y ≤ x)
    (hx : x ≤ majority U) (hy : y ≤ bandMinority U) :
    ∃ W ⊆ U, W.card = x+y ∧ majority W = x := by
  have ht := key_total U
  have hm := key_majority U
  unfold bandMinority at hy
  by_cases h : (keys U 1).card ≤ (keys U 0).card
  · obtain ⟨W,hW,he,hf⟩ := pick_counts (U := U) (x := x) (y := y) (by omega) (by omega)
    exact ⟨W,hW,he,hf.trans (max_eq_left hyx)⟩
  · obtain ⟨W,hW,he,hf⟩ := pick_counts (U := U) (x := y) (y := x) (by omega) (by omega)
    exact ⟨W,hW,he.trans (Nat.add_comm _ _),hf.trans (max_eq_right hyx)⟩

theorem submask_rank (q : C22ProjectiveRoot) {X Y U V : Shore}
    (hx : X ⊆ U) (hy : Y ⊆ V) :
    (c22OrderedFourierMinor q X Y).rank ≤ (c22OrderedFourierMinor q U V).rank := by
  let f : ↥X → ↥U := fun i => ⟨i.val,hx i.property⟩
  let g : ↥Y → ↥V := fun i => ⟨i.val,hy i.property⟩
  exact Matrix.rank_submatrix_le (c22OrderedFourierMinor q U V) f g

/-- A bound on the actual ordered matrix. No fitting assumption. -/
theorem sorted_rank (q : C22ProjectiveRoot) (U V : Shore) :
    min (majority U) (majority V) + min (bandMinority U) (bandMinority V) ≤
      (c22OrderedFourierMinor q U V).rank := by
  let x := min (majority U) (majority V)
  let y := min (bandMinority U) (bandMinority V)
  have h : y ≤ x := min_le_min (split_numbers U).2.1 (split_numbers V).2.1
  obtain ⟨X,hX,hc,hm⟩ := pick_sorted (U := U) h (min_le_left _ _) (min_le_left _ _)
  obtain ⟨Y,hY,hd,hn⟩ := pick_sorted (U := V) h (min_le_right _ _) (min_le_right _ _)
  have hk : bandMinority X = bandMinority Y := by rw [bandMinority,bandMinority,hc,hd,hm,hn]
  have he := equal_minority_rank q X Y (hc.trans hd.symm) hk
  exact (he.trans hc).ge.trans (submask_rank q hX hY)

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
