module

public import ConductorDescent.Interval.AssemblyParts
import ConductorDescent.Interval.TimeNegative
import ConductorDescent.Interval.TimeTables
import ConductorDescent.Interval.TimeUnique
import ConductorDescent.Interval.TimeSparse
import ConductorDescent.Interval.TimeAlign
import ConductorDescent.Interval.ShortRows
import ConductorDescent.Interval.EndpointCycles

/-!
# The corrected cycles at order twenty-seven

With twenty-four directed edges, any nonuniform splitting forces a
label supplied by only one edge. Its sparse lag counts contradict
the alignment bound for the corresponding rectangle.
-/

public section

namespace ConductorDescent.Interval.Time

universe u v

open Boundary Finset
open scoped Classical

open SmallNorm

variable {k : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}

private theorem exclude (ko : Odd k) (least : 7 = k.minFac) (n : Fintype.card G = 27)
    (pair : (A, B) ∈ legendrePairs k G)
    (U : PowerPartition 7 A negativeSizes) (V : PowerPartition 7 B negativeSizes)
    (S T R : Finset ℂ) (cover : S = insert 1 ((edges 4 4).image (edgeRatio U V)))
    (eleven : Band S 11 T) (thirteen : Band S 13 R) : False := by
  have few : S.card ≤ 25 := by
    rw [cover]
    exact (card_insert_le _ _).trans (Nat.succ_le_succ (card_image_le.trans (by decide)))
  obtain ⟨c, hc, nc, miss, e, he, val, one⟩ :=
    unique_thirteen eleven thirteen (edges 4 4) (edgeRatio U V) (by decide) cover.subset
  obtain ⟨P, Q, dis, dims, count⟩ := edge_cuts ko.pos pair.1 pair.2.1 U V he nc val one
  have bounds : P.card ≤ 7 ∧ Q.card ≤ 7 ∧ 36 ≤ P.card * Q.card := by
    have test : ∀ e : Edge 4 4, let z := edgeSizes negativeSizes negativeSizes e
        z.1 ≤ 7 ∧ z.2 ≤ 7 ∧ 36 ≤ z.1 * z.2 := by decide
    have := test e
    dsimp only at this
    rw [← dims] at this
    exact this
  apply no_sparse n dis bounds.1 bounds.2.1 bounds.2.2
  intro t ne
  obtain ⟨L, h, size⟩ := lag least n ko pair ne
  have all : ∀ z ∈ rowBag (correctedList A B t), z ^ 7 ∈ S := by
    rw [cover]
    exact support ko.pos pair.1 pair.2.1 U V t
  rw [← count t]
  exact h.sparse ko.pos least size all few eleven thirteen hc miss
    (by rw [count t]; exact (cuts_sizes P Q t).1.trans bounds.1)

/-- Occurrence partitions of both completed rows and every corrected
lag for normalized pairs at the endpoint for least prime seven. -/
theorem cycles (ko : Odd k) (least : 7 = k.minFac) (n : Fintype.card G = 27)
    {P : (G → ℂ) × (G → ℂ)} (pair : P ∈ normalizedPairs k G) :
    Assembly.Parts 4 7 P := by
  have left := negative ko least n pair.1 pair.2.1
  have right := negative ko least n (swap_pair pair.1) pair.2.2
  have pp : Nat.Prime 7 := by decide
  refine ⟨realize_four ko.pos.ne' pp left, realize_four ko.pos.ne' pp right, fun t ne => ?_⟩
  obtain ⟨U⟩ := minus_table ko.pos.ne' (dvd_refl 7) pair.1.1 left
  obtain ⟨V⟩ := minus_table ko.pos.ne' (dvd_refl 7) pair.1.2.1 right
  obtain ⟨L, h, size⟩ := lag least n ko pair.1 ne
  apply h.realize ko.pos.ne' pp _ (by rw [Fintype.card_sum, Fintype.card_option, n])
  intro q mem
  by_contra diff
  obtain ⟨T, R, l, r⟩ := h.both ko.pos least size (support ko.pos pair.1.1 pair.1.2.1 U V t)
    ((card_insert_le _ _).trans (Nat.succ_le_succ (card_image_le.trans (by decide)))) mem diff
  exact exclude ko least n pair.1 U V _ T R rfl l r

end ConductorDescent.Interval.Time
