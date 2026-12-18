module

public import ConductorDescent.Further.Matrix.Partition

/-!
# The Laplace estimate before taking absolute values

Retain the signs. With four slots the sizes of the two factors in an odd
summand matter, even when their product satisfies the usual estimate.
-/

public section

namespace ConductorDescent.Further.Minors

open Matrix

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- A sum of `n` signed products with factor bounds `2^a` and `2^b`. -/
@[expose]
def Factors (d : ℤ) (n a b : ℕ) : Prop :=
  ∃ x y : Fin n → ℤ, (∀ i, |x i| ≤ 2 ^ a) ∧ (∀ i, |y i| ≤ 2 ^ b) ∧
    d = ∑ i, x i * y i

variable {A : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ} {s c : Finset (ι ⊕ κ)}

theorem Cut.factors (h : Cut A s c) (nz : A.det ≠ 0) :
    ∃ u v, s.card + u = Fintype.card ι ∧ (s ∪ c)ᶜ.card + v = Fintype.card κ ∧
      u + v = c.card ∧ Factors A.det (c.card.choose u) s.card (s ∪ c)ᶜ.card := by
  let f (t : Finset (ι ⊕ κ)) := (picked (front A) (back A) (s ∪ t)).det
  have all : A.det = ∑ t ∈ c.powerset, f t := h.expand_all
  have total : s.card + c.card + (s ∪ c)ᶜ.card = Fintype.card ι + Fintype.card κ := by
    have size := Finset.card_le_univ (s ∪ c)
    rw [Finset.card_compl, ← Finset.card_union_of_disjoint h.disj.symm, Nat.add_sub_of_le size,
      Fintype.card_sum]
  obtain ⟨t, ht, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (all ▸ nz : ∑ t ∈ c.powerset, f t ≠ 0)
  have sub := Finset.mem_powerset.mp ht
  have size := (h.pieces t sub ne).1
  have le := Finset.card_le_card sub
  refine ⟨t.card, c.card - t.card, size, by omega, by omega, ?_⟩
  let T := c.powersetCard t.card
  have eq : A.det = ∑ i ∈ T, f i := by
    rw [all]
    symm
    refine Finset.sum_subset
      (fun _ hi => Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hi).1) ?_
    intro i hi hn
    by_contra e
    have ss := Finset.mem_powerset.mp hi
    have := (h.pieces i ss e).1
    exact hn (Finset.mem_powersetCard.mpr ⟨ss, by omega⟩)
  let e : Fin (c.card.choose t.card) ≃ T :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, Finset.card_powersetCard])).symm
  have piece (i : Fin (c.card.choose t.card)) :
      ∃ x y : ℤ, |x| ≤ 2 ^ s.card ∧ |y| ≤ 2 ^ (s ∪ c)ᶜ.card ∧ f (e i) = x * y := by
    by_cases zero : f (e i) = 0
    · exact ⟨0, 0, by simp, by simp, by simpa using zero⟩
    exact (h.pieces _ (Finset.mem_powersetCard.mp (e i).property).1 zero).2
  choose x y hxy using piece
  refine ⟨x, y, fun i => (hxy i).1, fun i => (hxy i).2.1, ?_⟩
  rw [eq, ← Finset.sum_coe_sort, ← e.sum_comp (fun i : T => f i)]
  exact Finset.sum_congr rfl fun i _ => (hxy i).2.2

end ConductorDescent.Further.Minors
