module

public import ConductorDescent.Statements.NineteenCompanions
import ConductorDescent.Support.Nineteen.CompanionTypes
import ConductorDescent.Support.Nineteen.SignTypes
import ConductorDescent.Support.Nineteen.LagPartitions
import ConductorDescent.Support.Deletion
import ConductorDescent.Support.Cycles.Lists
import ConductorDescent.Applications.ProjectedEnergy
import ConductorDescent.Interval.PrimeInventory
import ConductorDescent.SmallNorm.FiveLengths

/-!
# Deletion of a full nineteen-cycle
-/

public section

namespace ConductorDescent.Statements

open Order19 Boundary

namespace Order19

open Boundary

variable {k q : ℕ} {L : List CycleData} {X : Multiset ℂ}

theorem absent_deletion (hd : ¬ q ∣ k) {z : ℂ} (hz : z ∈ roots k) :
    deletePrimary k q z = z := by
  unfold deletePrimary primaryProjection
  simp only [Nat.factorization_eq_zero_of_not_dvd hd,pow_zero,Nat.div_one,pow_mul,
    show z ^ k = 1 from hz,one_pow,star_one,mul_one]

theorem image_count (k q : ℕ) (L : List CycleData) : (imagesAt k q L).card = number q L := by
  induction L with
  | nil => rfl
  | cons c L ih =>
    by_cases eq : c.1 = q <;> simp [imagesAt,number,eq] at ih ⊢ <;> exact ih

theorem phase_bound (hk : 0 < k) (q : ℕ) (h : Decomposes k X L) :
    ‖(imagesAt k q L).sum‖ ≤ (number q L : ℝ) := by
  induction L generalizing X with
  | nil => simp [imagesAt,number]
  | cons c L ih =>
    obtain ⟨_,_,ha,Y,rfl,tail⟩ := Decomposes.cons_iff.mp h
    have rest := ih tail
    by_cases eq : c.1 = q
    · have unit := Complex.norm_eq_one_of_pow_eq_one (delete_root q ha) hk.ne'
      have cap := (norm_add_le (deletePrimary k q c.2) (imagesAt k q L).sum).trans
        (add_le_add unit.le rest)
      simpa [imagesAt,number,eq,add_comm] using cap
    simpa [imagesAt,number,eq] using rest

private theorem limit19 : ∀ M ∈ fortyParts, M.count 19 ≤ 1 := by decide +kernel

private theorem length_bound {A B : Row} (ho : Odd k) (least : 5 = k.minFac)
    (pair : (A,B) ∈ legendrePairs k Time) (t : Time) (ht : t ≠ 1) :
    ‖((rowBag (correctedList A B t)).map (deletePrimary k 19)).sum‖ ≤ (19 : ℝ) := by
  by_cases hd : 19 ∣ k
  · obtain ⟨existsR,part⟩ := corrected_partitions_at_nineteen k ho least A B pair
    obtain ⟨R,_,h,_⟩ := existsR
    obtain ⟨M,hm,perm⟩ := part t ht _ (h t ht)
    have bound : number 19 (R t) ≤ 1 := by rw [number,perm.count_eq]; exact limit19 M hm
    have high := (phase_bound ho.pos 19 (h t ht)).trans
      (Nat.cast_le.mpr bound : (number 19 (R t) : ℝ) ≤ ↑(1 : ℕ))
    rw [deleted_sum ho.pos (by decide) hd (h t ht),norm_mul,Complex.norm_natCast]
    simpa using mul_le_mul_of_nonneg_left high (Nat.cast_nonneg (α := ℝ) 19)
  have a : deletePrimary k 19 ∘ A = A := funext fun i => absent_deletion hd (pair.1 i)
  have b : deletePrimary k 19 ∘ B = B := funext fun i => absent_deletion hd (pair.2.1 i)
  rw [delete_lag,a,b,show (rowBag (correctedList A B t)).sum = 0 from
    Interval.corrected_zero pair ht,norm_zero]
  norm_num

end Order19

/-- The vanishing inventories at nineteen and the deletion test ruling out
one full nineteen-cycle. The bound includes the two corrections. -/
theorem vanishing_inventories_at_nineteen :
  ∀ k : ℕ, Odd k → 5 = k.minFac →
    (∀ A : Row, IsRow k A → rowSum A = 0 →
      VanishingRow k A ∨ (19 ∣ k ∧ ∃ a ∈ roots k, rowBag A = cycleBag 19 a)) ∧
    (19 ∣ k → ∀ A : Row, ∀ a ∈ roots k, rowBag A = cycleBag 19 a →
      ‖rowSum (deletePrimary k 19 ∘ A)‖ ^ 2 = (19 : ℝ) ^ 2) ∧
    ∀ A B : Row, (A, B) ∈ legendrePairs k Time →
      ‖rowSum (deletePrimary k 19 ∘ A)‖ ^ 2 + ‖rowSum (deletePrimary k 19 ∘ B)‖ ^ 2 ≤
        2 + 19 * (18 : ℝ) := by
  intro k ho least
  refine ⟨?_,?_,?_⟩
  · intro A row zero
    have len := (card_rowBag A).trans size_time
    have cyc := short_zero_cycles ho least _ (letters_rowBag A row) (by omega) zero
    rcases SmallNorm.five_odd ho least cyc (by rw [len]; decide) len.le with
      ⟨_,dv,h⟩ | ⟨f,_⟩ | ⟨s,_⟩ | ⟨_,part⟩
    · rw [len] at dv h
      exact .inr ⟨dv,h⟩
    · omega
    · omega
    exact .inl (vanishing_iff.mpr part)
  · intro hd A a ha eq
    have same (x : Time) : (deletePrimary k 19 ∘ A) x = deletePrimary k 19 a := by
      apply deleted_equal ho.pos (by decide) hd (letter_ne_zero ho.pos.ne' ha)
      apply cycle_power (by decide)
      rw [← eq]
      exact Multiset.mem_map_of_mem A (Finset.mem_univ_val x)
    simp only [rowSum,same,Finset.sum_const,Finset.card_univ,size_time,nsmul_eq_mul,norm_mul,
      Complex.norm_natCast,Complex.norm_eq_one_of_pow_eq_one (delete_root 19 ha) ho.pos.ne',
      mul_one]
    norm_num
  intro A B pair
  have left : IsRow k (deletePrimary k 19 ∘ A) := fun i => delete_root 19 (pair.1 i)
  have right : IsRow k (deletePrimary k 19 ∘ B) := fun i => delete_root 19 (pair.2.1 i)
  have bound (t : Time) (ht : t ≠ 1) :
      ‖((rowBag (correctedList (deletePrimary k 19 ∘ A)
        (deletePrimary k 19 ∘ B) t)).map (· ^ 1)).sum‖ ≤ (19 : ℝ) := by
    simp only [pow_one,Multiset.map_id',← delete_lag]
    exact length_bound ho least pair t ht
  have e := projected_energy ho.pos left right 1 bound
  simp only [pow_one,size_time] at e
  norm_num at e ⊢
  exact e

theorem vanishing_inventories_at_nineteen_statement : VanishingInventoriesAtNineteen :=
  vanishing_inventories_at_nineteen

end ConductorDescent.Statements
