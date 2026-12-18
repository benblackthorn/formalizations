module

public import ConductorDescent.Interval.Small.ElevenSupply
import ConductorDescent.SmallNorm.OutsideLabels

/-!
# A positive row has a lag with at most three useful values
-/

public section

namespace ConductorDescent.Interval.Small

open Boundary SmallNorm Finset Strict Time Further.Range
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ}

variable {a b c d z : ℂ}

private theorem remove_site (eq : rowBag A = {1} + X) :
    ∃ x : G, A x = 1 ∧ X = (univ.erase x).val.map A := by
  have mem : (1 : ℂ) ∈ rowBag A := by simp [eq]
  obtain ⟨x, _, hx⟩ := Multiset.mem_map.mp mem
  refine ⟨x, hx, ?_⟩
  have decomp : univ.val = x ::ₘ (univ.erase x).val := (Multiset.cons_erase (mem_univ_val x)).symm
  rw [rowBag, decomp, Multiset.map_cons, hx, Multiset.singleton_add] at eq
  exact (Multiset.cons_inj_right _).mp eq.symm

private theorem target (hk : 0 < k) (ha : a ∈ roots k) :
    ∃ y ∈ cycleBag 5 a, y ^ 7 = 1 ∨ y ^ 35 ≠ 1 := by
  by_cases base : a ^ 35 = 1
  · have hit : 1 ∈ powerImage 7 (cycleBag 5 a) :=
      (projected_member hk ha (by decide) (by decide)).mpr (by
        rw [one_pow, ← pow_mul]
        exact base.symm)
    obtain ⟨y, hy, e⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hit)
    exact ⟨y, hy, .inl e⟩
  obtain ⟨y, hy⟩ := Multiset.card_pos_iff_exists_mem.mp
    (show 0 < (cycleBag 5 a).card by rw [card_cycleBag]; decide)
  exact ⟨y, hy, .inr (by
    rw [show 35 = 5 * 7 from rfl, pow_mul, cycle_power (by decide) hy, ← pow_mul]
    exact base)⟩

variable [Group G]

theorem sparse_lag (hk : 0 < k) (n : Fintype.card G = 11)
    (row : IsRow k A) (h : Double k 5 5 A) :
    ∃ t : G, t ≠ 1 ∧ ∀ z : ℂ, z ^ 5 = 1 → z ≠ 1 → (supply z (products t A)).card ≤ 3 := by
  obtain ⟨a, ha, b, hb, eq⟩ := h.plus (by omega)
  obtain ⟨x, hx, others⟩ := remove_site eq
  have rest (i : G) (hi : i ≠ x) : A i ^ 5 = a ^ 5 ∨ A i ^ 5 = b ^ 5 := by
    have mem : A i ∈ cycleBag 5 a + cycleBag 5 b := by
      rw [others]
      exact Multiset.mem_map_of_mem A (mem_val.mpr (mem_erase.mpr ⟨hi, mem_univ _⟩))
    exact (Multiset.mem_add.mp mem).imp (cycle_power (by decide)) (cycle_power (by decide))
  obtain ⟨v, hv, bad⟩ := target hk ha
  have mem : v ∈ cycleBag 5 a + cycleBag 5 b := Multiset.mem_add.mpr (.inl hv)
  rw [others] at mem
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp mem
  let t := x⁻¹ * y
  refine ⟨t, fun e => (mem_erase.mp (mem_val.mp hy)).1 (inv_mul_eq_one.mp e).symm, ?_⟩
  intro z z5 diff
  let D : Finset ℂ := {a ^ 5 / b ^ 5, b ^ 5 / a ^ 5, A (x * t⁻¹) ^ 5}
  have card : D.card ≤ 3 := (card_insert_le _ _).trans (Nat.succ_le_succ
    ((card_insert_le _ _).trans (by simp)))
  refine (card_le_card ?_).trans card
  intro w hw
  obtain ⟨miss, i, hit, rfl⟩ := product_mem.mp hw
  rw [star_eq_inv hk.ne' (row _), ← div_eq_mul_inv, div_pow] at hit miss ⊢
  by_cases l : i = x
  · rw [l, hx, show x * t = y by simp [t], one_pow, one_div] at hit
    rcases bad with e | e
    · exact (diff (by rw [← hit, e, inv_one])).elim
    rw [← hit, inv_pow, inv_eq_one, ← pow_mul] at z5
    exact (e z5).elim
  by_cases r : i * t = x
  · have right : i = x * t⁻¹ := by rw [← r, mul_inv_cancel_right]
    rw [r, hx, one_pow, div_one, right]
    exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
  have na := pow_ne_zero 5 (letter_ne_zero hk.ne' ha)
  have nb := pow_ne_zero 5 (letter_ne_zero hk.ne' hb)
  rcases rest i l with u | u <;> rcases rest (i * t) r with v | v <;>
    simp [D, u, v, na, nb] at miss ⊢

end ConductorDescent.Interval.Small
