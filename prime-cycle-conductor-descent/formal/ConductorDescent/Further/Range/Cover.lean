module

public import ConductorDescent.Further.Range.Outside

/-!
# Equality in the missing-direction bound

A surviving cycle with the least possible number of products
outside F visits all of F. In particular its image contains one,
so it is the whole group of roots of the surviving prime order.
-/

public section

namespace ConductorDescent.Further.Range

open Boundary ConductorDescent.Interval

universe u

variable {k p q r h : ℕ} {G : Type u} {A B : G → ℂ} {X Y : Multiset ℂ}

open Finset

variable {d j : ℕ} {S T F : Finset ℂ}

private theorem cover_one (hk : k ≠ 0) (qp : q.Prime) (ne : ¬ q ∣ r)
    {a : ℂ} (ha : a ∈ roots k) (one : (1 : ℂ) ∈ F) (le : F.card ≤ q) :
    q - F.card ≤ outside r F (cycleBag q a) ∧
    (outside r F (cycleBag q a) = q - F.card →
      (∀ z ∈ F, z ∈ roots q) ∧ ∀ z ∈ cycleBag q a, z ^ r ∈ roots q) := by
  have size := survives hk qp ne ha
  have cap := image_card r F (cycleBag q a)
  refine ⟨by omega, fun eq => ?_⟩
  let V := powerImage r (cycleBag q a)
  have full : F ⊆ V := by
    have bound : (V \ F).card ≤ q - F.card := (new_card r F _).trans eq.le
    have part := card_sdiff_add_card_inter V F
    change V.card = q at size
    have complete : V ∩ F = F := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact inter_eq_right.mp complete
  have same (z) (hz : z ∈ V) : z ^ q = (a ^ q) ^ r := by
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hz)
    rw [pow_right_comm, cycle_power qp hx]
  have letter (z) (hz : z ∈ V) : z ∈ roots q :=
    (same z hz).trans ((same 1 (full one)).symm.trans (one_pow q))
  exact ⟨fun z h => letter z (full h),
    fun z h => letter _ (Multiset.mem_toFinset.mpr (Multiset.mem_map_of_mem _ h))⟩

theorem cover_all (hk : k ≠ 0) (qp : q.Prime) (ne : ¬ q ∣ r)
    (one : (1 : ℂ) ∈ F) (le : F.card ≤ q) (cyc : Uniform k q X) (len : X.card = j * q) :
    j * (q - F.card) ≤ outside r F X ∧
    (outside r F X = j * (q - F.card) →
      (0 < j → ∀ z ∈ F, z ∈ roots q) ∧ ∀ z ∈ X, z ^ r ∈ roots q) := by
  induction cyc generalizing j with
  | nil =>
    have jz : j = 0 := (Nat.mul_eq_zero.mp len.symm).resolve_right qp.ne_zero
    simp [jz, outside]
  | @cons s a sp sd ha eq Y tail ih =>
    subst s
    rw [Multiset.card_add, card_cycleBag] at len
    have edge := cover_one hk qp ne ha one le
    rw [outside_add]
    cases j with
    | zero => have := qp.pos; rw [zero_mul] at len; omega
    | succ j =>
      rw [Nat.succ_mul] at len ⊢
      have more := ih (show Y.card = j * q by omega)
      refine ⟨by omega, fun equal => ?_⟩
      have head := edge.2 (by omega)
      have rest := more.2 (by omega)
      exact ⟨fun _ => head.1, fun z hz => (Multiset.mem_add.mp hz).elim
        (head.2 z) (rest.2 z)⟩

theorem no_room (rp : r.Prime) (cyc : Uniform k r X) (few : outside r F X < r) :
    outside r F X = 0 ∧ ∀ z ∈ X, z ^ r ∈ F := by
  induction cyc with
  | nil => simp [outside]
  | @cons s a sp sd ha eq Y _ ih =>
    subst s
    rw [outside_add] at few ⊢
    have tail := ih (by omega)
    have all : a ^ r ∈ F := by
      by_contra bad
      have keep : outside r F (cycleBag r a) = r := by
        rw [outside, Multiset.filter_eq_self.mpr ?_, Multiset.card_map, card_cycleBag]
        intro z hz
        obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hz
        rwa [cycle_power rp hx]
      omega
    have mem (z) (hz : z ∈ cycleBag r a) : z ^ r ∈ F := by rwa [cycle_power rp hz]
    have zero : outside r F (cycleBag r a) = 0 := by
      rw [outside, Multiset.filter_eq_nil.mpr ?_, Multiset.card_zero]
      intro z hz
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hz
      exact not_not.mpr (mem _ hx)
    exact ⟨by omega, fun z hz => (Multiset.mem_add.mp hz).elim (mem z) (tail.2 z)⟩


end ConductorDescent.Further.Range
