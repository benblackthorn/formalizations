module

public import ConductorDescent.SmallNorm.UniqueEdge
import ConductorDescent.Interval.SingleCuts

/-!
# At most one full alignment

Two different right translations taking one seven-set onto
another would give a nontrivial period, impossible when
seven does not divide the group order. Through order
twenty-seven even a six-by-six rectangle is too large if
all but one lag supply at most one term.
-/

public section

namespace ConductorDescent.Interval.Time

universe u v

open Boundary Finset
open scoped Classical

open SmallNorm

variable {G : Type u} [Group G] [Fintype G] {S T : Finset G} {t u : G}

omit [Fintype G] in
private theorem full (l : S.card ≤ 7) (h : cuts S T t = 7) {x : G} (hx : x ∈ S) :
    x * t ∈ T := by
  have eq : S.filter (fun y => y * t ∈ T) = S :=
    eq_of_subset_of_card_le (filter_subset _ _) (l.trans h.ge)
  exact (mem_filter.mp (eq.symm ▸ hx : x ∈ S.filter (fun y => y * t ∈ T))).2

private theorem same (prime : Nat.Coprime 7 (Fintype.card G)) (l : S.card ≤ 7) (r : T.card ≤ 7)
    (h : cuts S T t = 7) (j : cuts S T u = 7) : t = u := by
  have size := l.antisymm (h.ge.trans (cuts_sizes S T t).1)
  by_contra ne
  have cop : S.card.Coprime (Fintype.card G) := by rwa [size]
  obtain ⟨x, hx⟩ := card_pos.mp (cross_pos (S := S) cop
    (show t * u⁻¹ ≠ 1 from mt mul_inv_eq_one.mp ne))
  obtain ⟨mem, out⟩ := mem_filter.mp hx
  rw [← mul_assoc] at out
  exact mem_compl.mp out (full r ((cuts_inv S T u).trans j) (full l h mem))

theorem no_sparse_below (hi : Fintype.card G ≤ 27) (prime : Nat.Coprime 7 (Fintype.card G))
    (dis : Disjoint S T) (l : S.card ≤ 7)
    (r : T.card ≤ 7) (total : 36 ≤ S.card * T.card)
    (counts : ∀ t : G, t ≠ 1 → cuts S T t ≤ 1 ∨ cuts S T t = 7) : False := by
  let P := fun t => cuts S T t = 7
  let D := univ.erase (1 : G)
  have few : (D.filter P).card ≤ 1 := by
    apply card_le_one.mpr
    intro t ht u hu
    exact same prime l r (mem_filter.mp ht).2 (mem_filter.mp hu).2
  have high : (∑ t ∈ D.filter P, cuts S T t) ≤ 7 := by
    rw [sum_congr rfl (show ∀ t ∈ D.filter P, cuts S T t = 7 from
      fun t ht => (mem_filter.mp ht).2), sum_const, smul_eq_mul]
    omega
  have rest : (∑ t ∈ D.filter (fun t => ¬ P t), cuts S T t) ≤ D.card := by
    refine (sum_le_sum (g := fun _ => 1) ?_).trans ?_
    · intro t ht
      obtain ⟨mem, ne⟩ := mem_filter.mp ht
      exact (counts t (mem_erase.mp mem).1).resolve_right ne
    · simpa using card_filter_le D (fun t => ¬ P t)
  have width : D.card ≤ 26 := by
    rw [show D = _ from rfl, card_erase_of_mem (mem_univ _), card_univ]
    omega
  have eq : (∑ t ∈ D, cuts S T t) = S.card * T.card := cuts_off dis
  rw [← sum_filter_add_sum_filter_not D P] at eq
  have cap : S.card * T.card ≤ 7 + D.card := eq.symm.trans_le (Nat.add_le_add high rest)
  omega

theorem no_sparse (n : Fintype.card G = 27) (dis : Disjoint S T) (l : S.card ≤ 7)
    (r : T.card ≤ 7) (total : 36 ≤ S.card * T.card)
    (counts : ∀ t : G, t ≠ 1 → cuts S T t ≤ 1 ∨ cuts S T t = 7) : False :=
  no_sparse_below n.le (by rw [n]; decide) dis l r total counts

end ConductorDescent.Interval.Time
