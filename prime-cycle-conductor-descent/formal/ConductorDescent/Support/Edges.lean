module

public import ConductorDescent.Statements.CrossingRectangles
import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Prod

/-!
# Label quotients and right lags
-/

public section

namespace ConductorDescent

universe u v

open scoped Classical

private noncomputable def distinctRatios {Q : Type v} [Group Q] {n : ℕ}
    (f : Fin n → Q) : Finset Q :=
  Finset.univ.offDiag.image fun ij => f ij.1 / f ij.2

private theorem ratio_bound {Q : Type v} [Group Q] {n : ℕ} (f : Fin n → Q) :
    (distinctRatios f).card ≤ n * (n - 1) := by
  unfold distinctRatios
  apply Finset.card_image_le.trans
  simp [Finset.offDiag_card, Nat.mul_sub]

private theorem ratio_mem {Q : Type v} [Group Q] {n : ℕ} (f : Fin n → Q) {z : Q}
    (hz : z ≠ 1) (h : ∃ i j, f i / f j = z) : z ∈ distinctRatios f := by
  obtain ⟨i, j, he⟩ := h
  have hne : i ≠ j := by
    rintro rfl
    exact hz (he.symm.trans (div_self' _))
  exact Finset.mem_image.mpr ⟨(i, j), by simp [hne], he⟩

theorem directed_mem {G : Type u} [Group G] {S T : Finset G} {x t : G} :
    x ∈ directedEdge S T t ↔ x ∈ S ∧ x * t ∈ T :=
  Finset.mem_filter

variable {G : Type u} [Group G] [Fintype G] [DecidableEq G]

/-- Sum a weight on ordered pairs by their right lag. -/
theorem directed_sum {S T : Finset G} (ht : Disjoint S T) (w : G → G → ℕ) :
    (∑ t ∈ Finset.univ.erase (1 : G), ∑ x ∈ directedEdge S T t, w x (x * t)) =
      ∑ x ∈ S, ∑ y ∈ T, w x y := by
  have first : directedEdge S T 1 = ∅ := by
    ext x
    simp only [directed_mem, mul_one, Finset.notMem_empty, iff_false]
    exact fun h => Finset.disjoint_left.mp ht h.1 h.2
  have add := Finset.add_sum_erase Finset.univ
    (fun t => ∑ x ∈ directedEdge S T t, w x (x * t)) (Finset.mem_univ 1)
  simp only [first, Finset.sum_empty, zero_add] at add
  rw [add]
  simp only [directedEdge, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  convert (Equiv.sum_comp (Equiv.mulLeft x) (fun y => if y ∈ T then w x y else 0)).trans
    (show (∑ y, if y ∈ T then w x y else 0) = ∑ y ∈ T, w x y from ?_) using 1
  · apply Finset.sum_congr rfl
    intro y _
    by_cases hy : x * y ∈ T <;> simp [Equiv.mulLeft, hy]
  simp

theorem edge_bounds :
  (∀ (Q : Type v) [Group Q] (u v : ℕ) (f : Fin u → Q) (g : Fin v → Q),
    (labelRatios f g).encard ≤ ↑(1 + u * (u - 1) + v * (v - 1))) ∧
  ∀ (G : Type u) [Group G] [Fintype G] [DecidableEq G] (S T : Finset G), Disjoint S T →
    (∑ t ∈ Finset.univ.erase (1 : G), (directedEdge S T t).card) = S.card * T.card ∧
    ∀ t, (directedEdge S T t).card ≤ min S.card T.card := by
  constructor
  · intro Q inst u v f g
    let Y := insert 1 (distinctRatios f ∪ distinctRatios g)
    have sub : labelRatios f g ⊆ (Y : Set Q) := by
      intro z hz
      change z ∈ Y
      by_cases he : z = 1
      · exact Finset.mem_insert.mpr (Or.inl he)
      refine Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr ?_))
      exact (hz.resolve_left he).imp (ratio_mem f he) (ratio_mem g he)
    apply (Set.encard_le_encard sub).trans
    rw [Set.encard_coe_eq_coe_finsetCard]
    apply Nat.cast_le.mpr
    calc
      _ ≤ ((distinctRatios f ∪ distinctRatios g).card + 1) := Finset.card_insert_le _ _
      _ ≤ (distinctRatios f).card + (distinctRatios g).card + 1 :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ u * (u - 1) + v * (v - 1) + 1 :=
        Nat.add_le_add_right (Nat.add_le_add (ratio_bound f) (ratio_bound g)) _
      _ = _ := by ac_rfl
  · intro G inst fint dec S T disj
    constructor
    · simpa using directed_sum disj (fun _ _ => 1)
    · intro t
      refine le_min (Finset.card_le_card fun _ hx => (directed_mem.mp hx).1) ?_
      exact Finset.card_le_card_of_injOn (· * t) (fun _ hx => (directed_mem.mp hx).2)
        (fun _ _ _ _ eq => mul_right_cancel eq)

theorem edge_bounds_statement : EdgeBounds.{u, v} := edge_bounds

end ConductorDescent
