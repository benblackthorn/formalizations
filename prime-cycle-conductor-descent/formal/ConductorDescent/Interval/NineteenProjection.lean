module

public import ConductorDescent.Interval.NineteenInternal

/-!
# Counting distinct labels while reserving a base occurrence

Suppose the small exponent divides the large one. Each prime
in the splitting divides the large exponent but not the small one.
A cycle meeting the roots of the small order has just one such hit
and no nonidentity label at the large exponent.
Every other cycle supplies at most one distinct large-power label.
-/

public section

namespace ConductorDescent.Interval.Nineteen

open Boundary Finset SmallNorm Strict Time
open scoped Classical

universe u

variable {k p q r s m : ℕ} {G : Type u} [Fintype G] [Group G] {A B : G → ℂ}
  {P : Division k q s A} {Q : Division k p r B} {X Y : Multiset ℂ}
  {L : List ℕ} {t : G} {z w : ℂ}

private theorem unit_budget (hk : k ≠ 0) (qp : q.Prime) (qd : q ∣ k) (ha : z ∈ roots k)
    (d : p ∣ m) (yes : q ∣ m) (no : ¬ q ∣ p) :
    powerCount p 1 (cycleBag q z) +
      ((powerImage m (cycleBag q z)).erase 1).card ≤ 1 := by
  by_cases hit : 0 < powerCount p 1 (cycleBag q z)
  · have one : z ^ m = 1 := by
      obtain ⟨x,mem,eq⟩ := Multiset.mem_map.mp (Multiset.count_pos.mp hit)
      rw [← powered yes (cycle_power qp mem), powered d (eq.trans (one_pow _).symm), one_pow]
    have empty : (powerImage m (cycleBag q z)).erase 1 = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a h
      obtain ⟨ne,mem⟩ := mem_erase.mp h
      obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp mem)
      exact ne ((powered yes (cycle_power qp hx)).trans one)
    rw [empty, card_empty, add_zero]
    have pack : Packing k (cycleBag q z + 0) [q] := .cons qp qd ha .nil
    simpa using pack.power_le hk (by simpa using no : ∀ r ∈ [q], ¬ r ∣ p) 1
  rw [show powerCount p 1 (cycleBag q z) = 0 by omega, zero_add]
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp (mem_erase.mp ha).2)
  obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp (mem_erase.mp hb).2)
  exact powered yes ((cycle_power qp hx).trans (cycle_power qp hy).symm)

private theorem erased (hk : k ≠ 0) (h : Packing k X L) (d : p ∣ m)
    (all : ∀ q ∈ L, q ∣ m ∧ ¬ q ∣ p) :
    powerCount p 1 X + ((powerImage m X).erase 1).card ≤ L.length := by
  induction h with
  | nil => simp [powerCount, powerImage]
  | @cons q a X L qp qd ha tail ih =>
    have part := all q (by simp)
    have u := unit_budget hk qp qd ha d part.1 part.2
    have b := ih (fun r hr => all r (List.mem_cons_of_mem _ hr))
    have eq : (powerImage m (cycleBag q a + X)).erase 1 =
        (powerImage m (cycleBag q a)).erase 1 ∪ (powerImage m X).erase 1 := by
      ext x
      simp [powerImage, and_or_left]
    rw [powerCount_add, eq, List.length_cons]
    have := card_union_le ((powerImage m (cycleBag q a)).erase 1)
      ((powerImage m X).erase 1)
    omega

theorem projection_budget (hk : k ≠ 0) (h : Packing k X L) (d : p ∣ m)
    (all : ∀ q ∈ L, q ∣ m ∧ ¬ q ∣ p) :
    powerCount p 1 X + (powerImage m X).card ≤ L.length + 1 := by
  have := erased hk h d all
  by_cases mem : 1 ∈ powerImage m X
  · rw [card_erase_of_mem mem] at this
    omega
  rw [erase_eq_of_notMem mem] at this
  omega

end ConductorDescent.Interval.Nineteen
