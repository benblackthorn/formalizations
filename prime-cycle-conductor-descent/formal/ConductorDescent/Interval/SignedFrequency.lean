module

public import ConductorDescent.Interval.SignedAvoid

/-!
# Choosing a sparsely supplied mixed direction

At eighteen at least six directed labels remain after removing the
edges between equal lengths. There are at most twenty-four possible
directions, including every singleton edge. At sixteen two mixed
directions per row and the number of actual singletons suffice.
-/

public section

namespace ConductorDescent.Interval.SignedEven

open Boundary Finset SmallNorm
open scoped Classical

universe u

variable {k r : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
  {L : Layout k A} {R : Layout k B} {h : ℂ}

/-- A direction too sparsely supplied for a short cycle. -/
@[expose]
def Sparse (L : Layout k A) (R : Layout k B) (h : ℂ) : Prop :=
  h ∉ L.equal ∪ R.equal ∧
    (Fintype.card G = 16 ∨
      (directions 35 L.label h).card + (L.marks h).card +
        ((directions 35 R.label h).card + (R.marks h).card) ≤ 4)

theorem Sparse.swap (s : Sparse L R h) : Sparse R L h := by
  unfold Sparse at s ⊢
  rw [union_comm,add_comm (_ + _) (_ + _)]
  exact s

theorem Layout.equal_inv (mem : h ∈ L.equal) : h⁻¹ ∈ L.equal := by
  obtain ⟨⟨i,j⟩,e,rfl⟩ := mem_image.mp mem
  obtain ⟨d,f⟩ := mem_filter.mp e
  exact mem_image.mpr ⟨(j,i),mem_filter.mpr ⟨mem_offDiag.mpr
    ⟨mem_univ _,mem_univ _,(mem_offDiag.mp d).2.2.symm⟩,f.symm⟩,(inv_div _ _).symm⟩

theorem Sparse.reverse (s : Sparse L R h) : Sparse L R h⁻¹ := by
  unfold Sparse
  rw [L.dir_rev,R.dir_rev,L.marks_rev,R.marks_rev]
  refine ⟨fun hit => s.1 ?_,s.2⟩
  rcases mem_union.mp hit with a | b
  · exact mem_union_left _ (by simpa using Layout.equal_inv a)
  exact mem_union_right _ (by simpa using Layout.equal_inv b)

private theorem frequencies {I : Type} (T : Finset I) (f : I → ℂ) (S : Finset ℂ) :
    (∑ h ∈ S, (T.filter fun x => f x = h).card) ≤ T.card := by
  simp only [card_filter]
  rw [sum_comm]
  calc
    _ ≤ ∑ _x ∈ T, (1 : ℕ) := by
      apply sum_le_sum
      intro i _
      rw [sum_ite_eq]
      split <;> decide
    _ = T.card := by simp

theorem Layout.supply (L : Layout k A) (hk : 0 < k)
    (S : Finset ℂ) (ne : ∀ h ∈ S, h ≠ 1) :
    (∑ h ∈ S, ((directions 35 L.label h).card + (L.marks h).card)) ≤ 12 := by
  have eq (h : ℂ) (e : h ≠ 1) : directions 35 L.label h =
      (univ : Finset (Fin 3)).offDiag.filter (fun d => L.ratio d = h) := by
    ext ⟨i,j⟩
    apply Iff.intro
    · intro hit
      exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨mem_univ _,mem_univ _,L.offdiag hk e hit⟩,
        (mem_filter.mp hit).2⟩
    intro hit
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_univ _⟩,(mem_filter.mp hit).2⟩
  rw [sum_add_distrib,sum_congr rfl (fun h hS => congrArg card (eq h (ne h hS)))]
  exact (Nat.add_le_add (frequencies _ _ S) (frequencies univ (L.tip 35) S)).trans (by decide)

theorem choose_sparse (hk : 0 < k) (mix : L.p ≠ L.q ∨ R.p ≠ R.q)
    (rp : r.Prime) (big : 11 ≤ r) :
    ∃ h ∈ axis r, Sparse L R h := by
  let S := axis r \ (L.equal ∪ R.equal)
  have ne (h) (hs : h ∈ S) := ((axis_mem rp).mp (mem_sdiff.mp hs).1).1
  have high : r ≤ S.card + 1 + (if Fintype.card G = 16 then 8 else 4) :=
    pure_size L R rp mix
  by_cases n : Fintype.card G = 16
  · rw [ite_eq_left n] at high
    obtain ⟨h,hs⟩ := card_pos.mp (show 0 < S.card by omega)
    exact ⟨h,(mem_sdiff.mp hs).1,(mem_sdiff.mp hs).2,.inl n⟩
  rw [ite_eq_right n] at high
  by_contra! no
  have all (h : ℂ) (hs : h ∈ S) :
      5 ≤ (directions 35 L.label h).card + (L.marks h).card +
        ((directions 35 R.label h).card + (R.marks h).card) := by
    obtain ⟨a,b⟩ := mem_sdiff.mp hs
    exact Nat.lt_of_not_ge fun e => no h a ⟨b,.inr e⟩
  have total := sum_le_sum all
  rw [sum_const,smul_eq_mul,sum_add_distrib] at total
  have := L.supply hk S ne
  have := R.supply hk S ne
  omega

theorem choose_unmixed (L : Layout k A) (R : Layout k B) (rp : r.Prime) (big : 11 ≤ r) :
    ∃ d ∈ axis r, d ∉ L.mixed ∪ R.mixed := by
  by_contra! cover
  have bound := (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add L.mixed_bound R.mixed_bound))
  rw [axis_size rp] at bound
  omega

end ConductorDescent.Interval.SignedEven
