module

public import ConductorDescent.Statements.NineteenColumns
import ConductorDescent.SmallNorm.SevenProfiles

/-!
# All 35 minors and the corresponding rank test
-/

public section

namespace ConductorDescent.Statements

open Order19

namespace Order19

open Finset Multiplicative

/-- A zero coefficient pads a relation on one or two columns to three.
Read the zero-sum test in the multiplicative copy of ℤ/19. -/
theorem columns {I : Type} [DecidableEq I] [Fintype I] (size : 3 ≤ Fintype.card I)
    (C : I → Fin 7 → ℤ)
    (check : ∀ i j k, i ≠ j → i ≠ k →
      ∀ x y z r : Time, (∀ d, x ^ C i d * y ^ C j d * z ^ C k d = r) → x = 1) :
    IndependentTriples C := by
  intro S hs v u eq i hi
  have low : (S.erase i).card ≤ 2 := by rw [card_erase_of_mem hi]; omega
  have high : 2 ≤ ((univ : Finset I).erase i).card := by
    rw [card_erase_of_mem (mem_univ _),card_univ]
    omega
  obtain ⟨T,left,right,two⟩ := exists_subsuperset_card_eq (erase_subset_erase i
    (subset_univ S)) low high
  obtain ⟨j,k,ne,rfl⟩ := card_eq_two.mp two
  have ij := (mem_erase.mp (right (mem_insert_self j {k}))).1.symm
  have ik := (mem_erase.mp (right (mem_insert_of_mem (mem_singleton_self k)))).1.symm
  let w := fun t => if t ∈ S then v t else 0
  have sub : S ⊆ insert i ({j,k} : Finset I) := by
    intro t ht
    by_cases e : t = i
    · exact mem_insert.mpr (.inl e)
    exact mem_insert.mpr (.inr (left (mem_erase.mpr ⟨e,ht⟩)))
  have padded (d : Fin 7) :
      w i * (C i d : ZMod 19) + (w j * (C j d : ZMod 19) + w k * (C k d : ZMod 19)) = u := by
    have e : ∑ t ∈ insert i ({j,k} : Finset I), w t * (C t d : ZMod 19) = u := by
      rw [← sum_subset sub (fun t _ miss => by simp [w,miss]),← eq d]
      exact sum_congr rfl fun t ht => by simp [w,ht]
    rwa [sum_insert (by simp [ij,ik]),sum_pair ne] at e
  have signal := check i j k ij ik (ofAdd (w i)) (ofAdd (w j)) (ofAdd (w k)) (ofAdd u) (by
    intro d
    apply toAdd.injective
    simp only [toAdd_mul,toAdd_zpow,toAdd_ofAdd,zsmul_eq_mul]
    rw [mul_comm _ (w i),mul_comm _ (w j),mul_comm _ (w k),add_assoc,padded])
  simpa only [toAdd_ofAdd,toAdd_one,w,ite_eq_left hi] using congrArg toAdd signal

end Order19

/-- Every entry of (24.8) and all 35 absolute minor values with multiplicity. -/
theorem column_minors_at_nineteen :
  (List.finRange 7).map (reduced 1) = [-1,-1,2,-2,1,0,1] ∧
  (List.finRange 7).map (reduced 2) = [-2,-1,1,-1,0,2,1] ∧
  (List.finRange 7).map (reduced 3) = [-1,-2,0,-1,2,1,1] ∧
  triples.card = 35 ∧
  triples.val.map minor =
    Multiset.replicate 15 1 + Multiset.replicate 3 2 + Multiset.replicate 6 3 +
    Multiset.replicate 4 4 + Multiset.replicate 3 5 + Multiset.replicate 3 7 + {9} := by
  decide +kernel

theorem column_minors_at_nineteen_statement : ColumnMinorsAtNineteen :=
  column_minors_at_nineteen

/-- Each symmetric column is even. Complementation negates it modulo constants,
and all triples are independent in the quotient. -/
theorem symmetric_independence_at_nineteen :
  (∀ b i j, symmetricColumn b i (-j) = symmetricColumn b i j) ∧
  (∀ i j, symmetricColumn true i j = 2 - symmetricColumn false i j) ∧
  ∀ b, IndependentTriples (symmetricColumn b) := by
  refine ⟨by decide +kernel,by decide +kernel,fun b => ?_⟩
  apply columns (by decide)
  exact fun _ _ _ ij ik _ _ _ _ =>
    SmallNorm.detect_symmetric (by simp [Time,CyclicTime]) b ij ik

theorem symmetric_independence_at_nineteen_statement : SymmetricIndependenceAtNineteen :=
  symmetric_independence_at_nineteen

end ConductorDescent.Statements
