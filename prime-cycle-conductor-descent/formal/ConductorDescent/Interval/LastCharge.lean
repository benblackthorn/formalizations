module

public import ConductorDescent.Interval.LastExceptions

/-!
# A nonbase cycle must use three exceptional products

Each row supplies at most two distinct values on its block
edges, provided the specified seventh power is avoided.
The remaining values must involve exceptional sites. Two
cycles with this property share at least two values.
-/

public section

namespace ConductorDescent.Interval.Last

universe u v

open Boundary Finset Time Strict
open scoped Classical

variable {k q r : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
    {P Q : Part k} {t : G} {w z : ℂ}

theorem Part.source (P : Part k) (ne : P.label ≠ 1)
    (sub : P.values ⊆ (rowBag (correctedList A B t)).toFinset) (mem : z ∈ P.values) :
    (∃ x, term A t x = z) ∨ ∃ x, term B t x = z := by
  obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp (sub mem))
  rcases i with (_ | x) | (_ | x)
  · exact (ne ((P.common mem).symm.trans (one_pow _))).elim
  · exact .inl ⟨x, rfl⟩
  · exact (ne ((P.common mem).symm.trans (one_pow _))).elim
  exact .inr ⟨x, rfl⟩

theorem charge (ko : Odd k) (least : 7 = k.minFac) (pair : (A, B) ∈ legendrePairs k G)
    (U : Frame A q) (V : Frame B r) (l : q ≠ 7) (d : r ≠ 7)
    (ne : P.label ≠ 1) (sub : P.values ⊆ (rowBag (correctedList A B t)).toFinset)
    (mem : w ∈ P.values) (miss : w ^ 7 ∉ U.warning ∪ V.warning) :
    3 ≤ (P.values ∩ (U.exceptions t ∪ V.exceptions t)).card := by
  obtain ⟨a, b⟩ := not_or.mp (mt mem_union.mpr miss)
  have first := U.few ko least pair.1 l ne mem a t
  have second := V.few ko least pair.2.1 d ne mem b t
  let E := U.exceptions t ∪ V.exceptions t
  have low : P.values ⊆ (P.values ∩ E) ∪ (U.trail t P ∪ V.trail t P) := by
    intro z hz
    by_cases ex : z ∈ E
    · exact mem_union.mpr (.inl (mem_inter.mpr ⟨hz, ex⟩))
    refine mem_union.mpr (.inr (mem_union.mpr ?_))
    rcases P.source ne sub hz with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact .inl (U.locate ko.pos.ne' pair.1 ne hz (fun h => ex (mem_union.mpr (.inl h))))
    exact .inr (V.locate ko.pos.ne' pair.2.1 ne hz (fun h => ex (mem_union.mpr (.inr h))))
  have := (P.size ko.pos.ne' least).trans ((card_le_card low).trans (card_union_le _ _))
  have := card_union_le (U.trail t P) (V.trail t P)
  change 3 ≤ (P.values ∩ E).card
  omega

theorem shared {E : Finset ℂ} (small : E.card ≤ 4)
    (a : 3 ≤ (P.values ∩ E).card) (b : 3 ≤ (Q.values ∩ E).card)
    (l : w ∈ P.values) (r : z ∈ Q.values) : w ^ P.p = z ^ P.p := by
  have bound := card_le_card (union_subset
    (inter_subset_right (s₁ := P.values) (s₂ := E))
    (inter_subset_right (s₁ := Q.values) (s₂ := E)))
  have count := card_union_add_card_inter (P.values ∩ E) (Q.values ∩ E)
  have sub : (P.values ∩ E) ∩ (Q.values ∩ E) ⊆ P.values ∩ Q.values :=
    inter_subset_inter inter_subset_left inter_subset_left
  have := card_le_card sub
  have large : 1 < (P.values ∩ Q.values).card := by omega
  obtain ⟨u, hu⟩ := card_pos.mp (show 0 < (P.values ∩ Q.values).card by omega)
  obtain ⟨hp, hq⟩ := mem_inter.mp hu
  exact ((P.power l).trans (P.power hp).symm).trans
    (by rw [P.meet Q large, Q.power hq, Q.power r])

end ConductorDescent.Interval.Last
