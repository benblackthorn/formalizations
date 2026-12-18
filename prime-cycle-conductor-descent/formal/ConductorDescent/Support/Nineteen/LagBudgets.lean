module

public import ConductorDescent.Statements.NineteenCapacity
public import ConductorDescent.Interval.NineteenForty
import ConductorDescent.Support.Nineteen.LagPartitions
import ConductorDescent.Support.Nineteen.MixedBlocks
import ConductorDescent.Support.Nineteen.SignTypes
import ConductorDescent.Support.Cycles.Lists
import ConductorDescent.Interval.LagCounts
import ConductorDescent.Boundary.Splitting

/-!
# The base cycles at a nonzero lag and the budget for the other cycles
-/

public section

namespace ConductorDescent.Statements

open Order19 Boundary
open scoped Classical

namespace Order19

open Finset
open ConductorDescent.Interval (corrected_count)
open Interval.Nineteen (Pair)

variable {k q s : ℕ} {A B : Row} {R : Lags} {t : Time} {X : Multiset ℂ} {L : List CycleData}

/-- Reserve one cycle for each occurrence of the identity. -/
theorem reserve (hk : k ≠ 0) (split : Decomposes k X L) :
    nonbase L + X.count 1 = L.length := by
  induction L generalizing X with
  | nil => simp [split.2,nonbase]
  | cons c L ih =>
    obtain ⟨pp,_,hz,Y,rfl,tail⟩ := Decomposes.cons_iff.mp split
    have nd : (cycleBag c.1 c.2).Nodup :=
      Multiset.Nodup.map (cycle_entry_injective pp (letter_ne_zero hk hz)) Finset.univ.nodup
    have before := ih tail
    rw [Multiset.count_add]
    by_cases mem : Base c
    · rw [Multiset.count_eq_one_of_mem nd mem]
      simp [nonbase,mem] at before ⊢
      omega
    rw [Multiset.count_eq_zero_of_notMem mem]
    simp [nonbase,mem] at before ⊢
    omega

theorem corrections (A B : Row) (t : Time) :
    (rowBag (correctedList A B t)).count 1 =
      2 + (products t A).count 1 + (products t B).count 1 := by
  simpa only [Interval.powerCount,pow_one,Multiset.map_id'] using corrected_count 1 A B t

theorem correction_size (pair : Pair k A B) (lags : InverseLags k A B R)
    (ne : t ≠ 1) : nonbase (R t) + 2 ≤ (R t).length := by
  have e := reserve pair.hk (lags.2.1 t ne)
  rw [corrections] at e
  omega

theorem InverseLags.selections (lags : InverseLags k A B R) (pair : Pair k A B)
    (ne : t ≠ 1) : ∃ M ∈ fortyParts, (R t).length = M.length ∧
      ∀ s, number s (R t) = M.count s := by
  obtain ⟨M,hM,e⟩ := (corrected_partitions_at_nineteen k pair.odd pair.least A B pair.mem).2
    t ne (R t) (lags.2.1 t ne)
  exact ⟨M,hM,by simpa using e.length_eq,e.count_eq⟩

theorem InverseLags.forced (lags : InverseLags k A B R) (pair : Pair k A B)
    (mixed : Mixed k q s A) (ne : t ≠ 1) : ∃ c ∈ R t, c.1 = s ∧ Base c :=
  long_base_at_nineteen k pair.odd pair.least A B pair.mem q s mixed t ne _ (lags.2.1 t ne)

theorem InverseLags.positive (lags : InverseLags k A B R) (pair : Pair k A B)
    (mixed : Mixed k q s A) (ne : t ≠ 1) : 1 ≤ number s (R t) := by
  obtain ⟨c,hc,eq,_⟩ := lags.forced pair mixed ne
  exact List.count_pos_iff.mpr (List.mem_map.mpr ⟨c,hc,eq⟩)

theorem Mixed.lengths (mixed : Mixed k q s A) : s = 13 ∨ s = 11 := by
  obtain ⟨_,_,_,_,cases⟩ := mixed
  tauto

private theorem part_caps :
    ∀ M ∈ fortyParts, ∀ s ∈ [11,13], 1 ≤ M.count s →
      (s = 13 → M.count s ≤ 2) ∧ M.count s ≤ 3 ∧
      M.length ≤ 6 ∧ (2 ≤ M.count s → M.length ≤ 4) := by decide +kernel

theorem InverseLags.caps (lags : InverseLags k A B R) (pair : Pair k A B)
    (mixed : Mixed k q s A) (ne : t ≠ 1) :
    (s = 13 → number s (R t) ≤ 2) ∧ number s (R t) ≤ 3 ∧
      (R t).length ≤ 6 ∧ (2 ≤ number s (R t) → (R t).length ≤ 4) := by
  obtain ⟨M,mem,len,count⟩ := lags.selections pair ne
  rw [len,count]
  exact part_caps M mem s (by simp; exact mixed.lengths.symm)
    ((lags.positive pair mixed ne).trans_eq (count s))

/-- The eighteen nonidentity lags. -/
@[expose]
def offlags : Finset Time := univ.erase 1

theorem offlags_card : offlags.card = 18 := by
  rw [offlags,card_erase_of_mem (mem_univ _),card_univ,size_time]

theorem on_offlags {M : Type} [AddCommMonoid M] (f : List CycleData → M) (zero : f [] = 0)
    (lags : InverseLags k A B R) : ∑ t, f (R t) = ∑ t ∈ offlags, f (R t) := by
  rw [← add_sum_erase _ _ (mem_univ (1 : Time)),lags.1,zero,zero_add]
  rfl

end Order19

end ConductorDescent.Statements
