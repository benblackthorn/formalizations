module

public import ConductorDescent.SmallNorm.SevenRows
import ConductorDescent.Interval.Realization
import ConductorDescent.Boundary.Splitting

/-!
# Realizing a powered row as a partition of the sites

Specify the size of each block and one powered label per block.
The same label may occur on several blocks. Matching occurrences
gives a partition with these prescribed sizes.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary Finset

universe u

variable {n m p : ℕ} {G : Type u} [Fintype G] {A : G → ℂ} {w : Fin n → ℕ}

/-- A partition retaining multiplicities even when two blocks have the
same projected label. -/
structure PowerPartition (m : ℕ) (A : G → ℂ) (w : Fin n → ℕ) where
  /-- Block containing the occurrence at each site of the powered row. -/
  site : G → Fin n
  /-- Common powered label on each block, allowing repetition between blocks. -/
  value : Fin n → ℂ
  width : ∀ i, (univ.filter fun x => site x = i).card = w i
  powered : ∀ x, A x ^ m = value (site x)

/-- Matching a sum of constant blocks gives a partition of all sites. -/
theorem power_partition (f : Fin n → ℂ)
    (eq : (rowBag A).map (· ^ m) = ∑ i, Multiset.replicate (w i) (f i)) :
    Nonempty (PowerPartition m A w) := by
  let I := Σ i : Fin n, Fin (w i)
  let F := fun x : I => f x.1
  have same : rowBag (fun x => A x ^ m) = rowBag F := by
    rw [rowBag, Multiset.map_map] at eq
    exact eq.trans (show (∑ i, Multiset.replicate (w i) (f i)) = rowBag F from by
      ext z
      rw [Multiset.count_sum', Interval.count_rowBag, occurrences, card_filter, Fintype.sum_sigma]
      apply sum_congr rfl
      intro i _
      change _ = ∑ _ : Fin (w i), if f i = z then 1 else 0
      rw [Multiset.count_replicate, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
        mul_ite, mul_one, mul_zero])
  obtain ⟨e, he⟩ := Interval.match_bags same
  refine ⟨fun x => (e x).1, f, ?_, fun x => (he x).symm⟩
  intro i
  rw [card_filter]
  have h := Equiv.sum_comp e (fun y : I => if y.1 = i then (1 : ℕ) else 0)
  rw [Fintype.sum_sigma] at h
  refine h.trans ?_
  refine Eq.trans ?_ ((sum_ite_eq' univ i w).trans (ite_eq_left (mem_univ i)))
  apply sum_congr rfl
  intro j _
  change (∑ _ : Fin (w j), if j = i then 1 else 0) = _
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_ite, mul_one, mul_zero]

theorem cycle_repeat (pp : p.Prime) (dv : p ∣ m) (a : ℂ) :
    (cycleBag p a).map (· ^ m) = Multiset.replicate p (a ^ m) := by
  obtain ⟨i, rfl⟩ := dv
  refine Multiset.eq_replicate.mpr ⟨by rw [Multiset.card_map, card_cycleBag], ?_⟩
  intro z hz
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hz
  rw [pow_mul, cycle_power pp hx, pow_mul]

theorem seventh_repeat (sd : 7 ∣ m) (S : Finset (Fin 7)) :
    (seventhBag S).map (· ^ m) = Multiset.replicate S.card 1 := by
  refine Multiset.eq_replicate.mpr ⟨by rw [Multiset.card_map, seventh_card], ?_⟩
  intro z hz
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hz
  exact seventh_letters sd S x hx

end ConductorDescent.SmallNorm
