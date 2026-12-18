module

public import ConductorDescent.Interval.Upper.LabelSupply
import Mathlib.Tactic.IntervalCases

/-!
# A seventeen-cycle would isolate every directed edge between blocks
-/

public section

namespace ConductorDescent.Interval.Upper

open Boundary Further.Range

universe u

variable {k p r q h j : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
  {X Y : Multiset ℂ}

open Finset
open scoped Classical

variable {z : ℂ}
  {w : Triple k A} {v : Triple k B}

/-- With least prime eleven, any prime divisor other than eleven or thirteen is at least 17. -/
theorem outside_large (b : Bounds k 11 G) (qp : q.Prime) (qd : q ∣ k) (free : ¬ q ∣ 143) :
    17 ≤ q := by
  have low := b.low qp qd
  by_contra! h
  interval_cases q <;> first | exact absurd qp (by decide) | exact free (by decide)

/-- No other directed edge has the selected label. -/
@[expose]
def Alone (w : Triple k A) (v : Triple k B) (i j : Fin 3) : Prop :=
  w.tag i / w.tag j ≠ 1 ∧
  (∀ a c, w.tag a / w.tag c = w.tag i / w.tag j → a = i ∧ c = j) ∧
  ∀ a c, v.tag a / v.tag c ≠ w.tag i / w.tag j

variable [Group G] {L : List ℕ} {t : G} {i j : Fin 3}

open Triple in
theorem alone (b : Bounds k 11 G) (pair : (A, B) ∈ legendrePairs k G)
    (left : w.TwoPrimes) (right : v.TwoPrimes) (u : Located w) (y : Located v)
    (pack : Time.Packing k (rowBag (correctedList A B t)) L) (mem : q ∈ L) (free : ¬ q ∣ 143)
    (ij : i ≠ j) : Alone w v i j := by
  let P := (tripleEdges.erase (i, j)).image w.ratio
  let Q := tripleEdges.image v.ratio
  let D := insert (1 : ℂ) (P ∪ Q)
  have same : 1 ∈ D := mem_insert_self _ _
  have eq (a c : Fin 3) (ac : a ≠ c) (ne : (a, c) ≠ (i, j)) : w.tag a / w.tag c ∈ D :=
    mem_insert_of_mem (mem_union_left _ (mem_image.mpr
      ⟨(a, c), mem_erase.mpr ⟨ne, mem_tripleEdges ac⟩, rfl⟩))
  have other (a c : Fin 3) (ac : a ≠ c) : v.tag a / v.tag c ∈ D :=
    mem_insert_of_mem (mem_union_right _ (mem_image.mpr ⟨(a, c), mem_tripleEdges ac, rfl⟩))
  have miss : w.tag i / w.tag j ∉ D := by
    intro h
    have cover (a c : Fin 3) (ac : a ≠ c) : w.tag a / w.tag c ∈ D := by
      by_cases ae : (a, c) = (i, j)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj ae
        exact h
      exact eq a c ac ae
    have upper := supply_le b.hk.ne_zero pair left right u y pack mem free same cover other
    obtain ⟨qp, qd, _⟩ := pack.part mem
    have lower := outside_large b qp qd free
    have first : P.card ≤ 5 := card_image_le.trans (by
      rw [card_erase_of_mem (mem_tripleEdges ij), edges_size])
    have last : Q.card ≤ 6 := card_image_le.trans edges_size.le
    have := card_union_le P Q
    have bd : D.card ≤ (P ∪ Q).card + 1 := card_insert_le _ _
    omega
  have nz : w.tag i / w.tag j ≠ 1 := fun e => miss (e.symm ▸ same)
  refine ⟨nz, ?_, ?_⟩
  · intro a c e
    have ac : a ≠ c := fun h => nz (e.symm.trans (w.edge b.hk.ne_zero h))
    apply Prod.mk.inj
    by_contra ne
    exact miss (e ▸ eq a c ac ne)
  intro a c e
  have ac : a ≠ c := fun h => nz (e.symm.trans (v.edge b.hk.ne_zero h))
  exact miss (e ▸ other a c ac)

end ConductorDescent.Interval.Upper
