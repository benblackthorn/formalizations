module

public import ConductorDescent.Interval.Peak.Free

/-!
# Each triple meeting the odd sites contains two of them
-/

public section

namespace ConductorDescent.Interval.Peak

open Finset
open scoped Classical

universe u

variable {G : Type u} [Group G] [Fintype G] {p : ℕ}

namespace Rectangle

open scoped Pointwise

variable {K A B C D H J : Finset G} {m h : ℕ}

variable {O M T : Finset G} {t x : G}

theorem Marked.visits (a : Marked p G H O M) (g : ClosedGroup H)
    (three : H.card = 3) (sp : Sparse H (free O M)) (hx : x ∈ O) :
    (slice O H x).card = 2 := by
  have up (z : G) (_ : z ∈ univ) :
      Exit.visits (free O M) H z ≤ (if z ∈ M then 0 else 1) := by
    by_cases m : z ∈ M
    · rw [ite_eq_left m]
      apply le_of_eq
      change (slice (free O M) H z).card = 0
      rw [card_eq_zero,eq_empty_iff_forall_notMem]
      intro u hu
      obtain ⟨l,r⟩ := mem_filter.mp hu
      exact (mem_sdiff.mp r).2 (a.stay m l)
    rw [ite_eq_right m]
    exact sp.at_most g z
  have tot : (∑ z, Exit.visits (free O M) H z) = ∑ z, (if z ∈ M then 0 else 1) := by
    rw [Exit.first,three,a.size]
    have eq : (∑ z, (if z ∈ M then 0 else 1 : ℕ)) = (Mᶜ).card := by
      conv_rhs => rw [show Mᶜ = univ.filter (fun z => z ∉ M) by ext; simp,card_filter]
      exact sum_congr rfl fun z _ => by by_cases h : z ∈ M <;> simp [h]
    rw [eq,card_compl]
    have := a.n
    have := a.mark
    omega
  have one := (sum_eq_sum_iff_of_le up).mp tot x (mem_univ _)
  rw [ite_eq_right (a.outside hx)] at one
  have e : slice (free O M) H x = H \ slice O H x := by
    ext t
    simp only [slice,free,mem_filter,mem_sdiff,mem_compl]
    exact ⟨fun h => ⟨h.1,fun b => h.2.1 b.2⟩,
      fun h => ⟨h.1,fun b => h.2 ⟨h.1,b⟩,
        fun u => a.outside hx ((a.keeps g h.1).mp u)⟩⟩
  change (slice (free O M) H x).card = 1 at one
  rw [e,card_sdiff_of_subset (show slice O H x ⊆ H from filter_subset _ _)] at one
  omega

theorem three_terms (a : Marked p G H O M) (g : ClosedGroup H)
    (three : H.card = 3) (ht : t ∈ H) (ne : t ≠ 1) :
    H = {1,t,t⁻¹} ∧ 1 ∉ ({t,t⁻¹} : Finset G) ∧ t ∉ ({t⁻¹} : Finset G) := by
  have diff : t ∉ ({t⁻¹} : Finset G) := by
    rw [mem_singleton]
    intro eq
    have prod : t * t = 1 := (congrArg (t * ·) eq).trans (mul_inv_cancel t)
    exact ne (square_inj a.n (by change t ^ 2 = (1 : G) ^ 2; rw [sq, prod, one_pow]))
  have unit : 1 ∉ ({t,t⁻¹} : Finset G) := by
    simp only [mem_insert,mem_singleton,not_or]
    exact ⟨ne.symm,fun h => ne (by simpa using (congrArg Inv.inv h).symm)⟩
  refine ⟨?_,unit,diff⟩
  have sub : ({1,t,t⁻¹} : Finset G) ⊆ H :=
    insert_subset g.unit (insert_subset ht (singleton_subset_iff.mpr (g.inv ht)))
  exact (eq_of_subset_of_card_le sub (by rw [three,card_insert_of_notMem unit,
    card_insert_of_notMem diff,card_singleton])).symm

omit [Fintype G] in
theorem split_odd (sub : T ⊆ O) (t : G) :
    cuts T O t = cuts T T t + cuts T (O \ T) t := by
  let P (Y : Finset G) := T.filter fun x => x*t ∈ Y
  have eq : P O = P T ∪ P (O \ T) := by
    ext x
    simp only [P,mem_filter,mem_sdiff,mem_union]
    by_cases h : x*t ∈ T
    · simp [h,sub h]
    simp [h]
  have dis : Disjoint (P T) (P (O \ T)) :=
    disjoint_left.mpr (fun _ h e => (mem_sdiff.mp (mem_filter.mp e).2).2 (mem_filter.mp h).2)
  exact (congrArg Finset.card eq).trans (card_union_of_disjoint dis)

end Rectangle

end ConductorDescent.Interval.Peak
