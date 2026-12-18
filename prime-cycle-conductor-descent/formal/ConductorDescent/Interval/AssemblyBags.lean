module

public import ConductorDescent.Interval.Realization
public import ConductorDescent.Boundary.Splitting

/-!
# Converting occurrence partitions into bag partitions

Index the rotations by powers of a primitive root. The zeroth power
in each slot shows that every chosen phase belongs to the alphabet.
-/

public section

namespace ConductorDescent.Interval.Assembly

universe u v

open Boundary Finset
open scoped Classical

variable {k r h : ℕ} {I : Type u} [Fintype I] {W : I → ℂ}

theorem bag (pos : 0 < r) (row : IsRow k W) (cyc : SplitsIntoCycles h r W) :
    ∃ c : Fin h → ℂ, (∀ i, IsLetter k (c i)) ∧
      rowBag W = ∑ i, cycleBag r (c i) := by
  have : NeZero r := ⟨pos.ne'⟩
  have prim := root_primitive r pos.ne'
  let powers : Fin r → ↥(roots r) := fun j => ⟨root r ^ j.val, letter_pow prim.pow_eq_one⟩
  have bij : Function.Bijective powers := by
    constructor
    · exact fun i j e => Fin.ext (prim.pow_inj i.isLt j.isLt (congrArg Subtype.val e))
    intro z
    obtain ⟨j, hj, eq⟩ := prim.eq_pow_of_pow_eq_one z.2
    exact ⟨⟨j, hj⟩, Subtype.ext eq⟩
  obtain ⟨c, _, e, eq⟩ := cyc
  let index := ((Equiv.refl (Fin h)).prodCongr (Equiv.ofBijective powers bij)).trans e
  have at_index (i : Fin h) (j : Fin r) : W (index (i, j)) = c i * root r ^ j.val :=
    eq i (powers j)
  refine ⟨c, fun i => ?_, ?_⟩
  · simpa [at_index] using row (index (i, 0))
  ext z
  simp only [Multiset.count_sum', cycleBag, count_rowBag, occurrences, card_filter]
  rw [← index.sum_comp, Fintype.sum_prod_type]
  simp only [at_index]

variable [Group I]

theorem corrected (A B : I → ℂ) (t : I) :
    rowBag (correctedList A B t) = products t A + products t B + {1, 1} := by
  ext z
  simp only [Multiset.count_add, products, count_rowBag, occurrences, card_filter,
    Fintype.sum_sum_type, Fintype.sum_option]
  simp [correctedList, completedRow, eq_comm, Multiset.count_cons, Multiset.count_singleton]
  omega

end ConductorDescent.Interval.Assembly
