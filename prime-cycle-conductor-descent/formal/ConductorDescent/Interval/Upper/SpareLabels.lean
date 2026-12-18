module

public import ConductorDescent.Interval.Upper.RowTotals

/-!
# Labels absent from both sets of block ratios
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

open SmallNorm

variable {m : ℕ} {D S T : Finset ℂ}

namespace Triple

theorem total_counts (S : Finset ℂ) (X : Multiset ℂ) :
    (∑ z ∈ S, X.count z) ≤ X.card := by
  refine (sum_le_sum_of_subset (f := X.count) (subset_union_left (s₁ := S)
    (s₂ := X.toFinset))).trans_eq ?_
  exact Multiset.sum_count_eq_card fun z hz => mem_union_right _ (Multiset.mem_toFinset.mpr hz)

theorem total_incident (w : Triple k A) (q : ℕ) (S : Finset ℂ) :
    (∑ z ∈ S, w.incident q z) ≤ 2 * (w.indices q).card := by
  have rev := total_counts (S.image Inv.inv) (w.codes q)
  rw [sum_image (inv_injective.injOn)] at rev
  simp only [incident, sum_add_distrib, two_mul, ← codes_size]
  exact Nat.add_le_add (total_counts _ _) rev

end Triple

/-- Every label in `S` is an `r`th root outside `D`. In the applications,
`D` contains both sets of block ratios and the identity. -/
@[expose]
def Spare (r : ℕ) (D S : Finset ℂ) : Prop :=
  ∀ z ∈ S, z ^ r = 1 ∧ z ∉ D

theorem spare (rp : r.Prime) (D : Finset ℂ) :
    ∃ S, Spare r D S ∧ r ≤ S.card + D.card := by
  let U := (cycleBag r 1).toFinset
  have size : U.card = r := (Multiset.toFinset_card_of_nodup
    (full_block rp one_ne_zero).1).trans (card_cycleBag _ _)
  refine ⟨U \ D, ?_, ?_⟩
  · intro z hz
    obtain ⟨l, a⟩ := mem_sdiff.mp hz
    exact ⟨(cycle_power rp (Multiset.mem_toFinset.mp l)).trans (one_pow _), a⟩
  have := card_sdiff_add_card_inter U D
  have := card_le_card (inter_subset_right (s₁ := U) (s₂ := D))
  omega

theorem Spare.ne (h : Spare r D S) (one : 1 ∈ D) (hz : z ∈ S) : z ≠ 1 :=
  fun e => (h z hz).2 (e.symm ▸ one)

theorem Spare.left (h : Spare r (fixed D T) S) (hz : z ∈ S) : z ∉ ratios D :=
  fun e => (h z hz).2 (left_ratios e)

theorem Spare.right (h : Spare r (fixed D T) S) (hz : z ∈ S) : z ∉ ratios T :=
  fun e => (h z hz).2 (right_ratios e)

end ConductorDescent.Interval.Upper
