module

public import ConductorDescent.Support.Cycles.Lists
import ConductorDescent.Boundary.Splitting

/-!
# Base cycles and the exceptional entry of a translated cycle
-/

public section

namespace ConductorDescent

open Boundary
open scoped Classical

/-- A fixed nonidentity power determines a prime-order root. -/
theorem prime_power_unique {x y : ℂ} {d : ℕ}
    (px : (orderOf x).Prime) (py : (orderOf y).Prime)
    (he : x ^ d = y ^ d) (hn : x ^ d ≠ 1) : x = y := by
  have no : orderOf (x ^ d) ≠ 1 := fun h => hn (orderOf_eq_one_iff.mp h)
  have ex : orderOf (x ^ d) = orderOf x :=
    ((Nat.dvd_prime px).mp (orderOf_pow_dvd d)).resolve_left no
  have ey : orderOf (x ^ d) = orderOf y := by
    apply Or.resolve_left _ no
    apply (Nat.dvd_prime py).mp
    rw [he]
    exact orderOf_pow_dvd d
  have ny : y ≠ 0 := by
    rintro rfl
    have eq := pow_orderOf_eq_one (0 : ℂ)
    rw [zero_pow py.ne_zero] at eq
    exact zero_ne_one eq
  have co : (orderOf x).Coprime d :=
    px.coprime_iff_not_dvd.mpr (mt orderOf_dvd_iff_pow_eq_one.mp hn)
  apply (div_eq_one_iff_eq ny).mp
  apply orderOf_eq_one_iff.mp
  apply Nat.eq_one_of_dvd_coprimes co <;> apply orderOf_dvd_of_pow_eq_one
  · rw [div_pow, pow_orderOf_eq_one, ex.symm.trans ey, pow_orderOf_eq_one, div_one]
  · rw [div_pow, he, div_self (pow_ne_zero _ ny)]

theorem nontrivial_order {d : ℕ} (hd : 0 < d) {x : ℂ} (hx : x ^ d = 1)
    (hn : x ≠ 1) : 1 < orderOf x := by
  have pos := (isOfFinOrder_iff_pow_eq_one.mpr ⟨d, hd, hx⟩).orderOf_pos
  have ne : orderOf x ≠ 1 := fun h => hn (orderOf_eq_one_iff.mp h)
  omega

private theorem base_count {k : ℕ} (hk : k ≠ 0) {X : Multiset ℂ} {L : List CycleData}
    (h : Decomposes k X L) :
    X.count 1 = (L.filter fun c => decide (1 ∈ cycleBag c.1 c.2)).length := by
  induction L generalizing X with
  | nil => simp [h.2]
  | cons c L ih =>
    obtain ⟨hp, _, ha, Y, rfl, tail⟩ := Decomposes.cons_iff.mp h
    have nd : (cycleBag c.1 c.2).Nodup :=
      Multiset.Nodup.map (cycle_entry_injective hp (letter_ne_zero hk ha)) Finset.univ.nodup
    rw [Multiset.count_add, ih tail, List.filter_cons]
    by_cases m : 1 ∈ cycleBag c.1 c.2
    · simp [m, Multiset.nodup_iff_count_eq_one.mp nd _ m, Nat.add_comm]
    · simp [m]

theorem base_cycles :
  ∀ k : ℕ, 1 < k → Odd k → ∀ (X : Multiset ℂ) (L : List CycleData), Decomposes k X L →
    X.count 1 = (L.filter fun c => decide (1 ∈ cycleBag c.1 c.2)).length ∧
    ∀ c ∈ L, (cycleBag c.1 c.2).count 1 ≤ 1 ∧
      (1 ∉ cycleBag c.1 c.2 →
        c.1 ≤ ((cycleBag c.1 c.2).filter fun z => 1 < orderOf z ∧ ¬ (orderOf z).Prime).card + 1)
  := by
  intro k hk _ X L h
  have k0 : 0 < k := by omega
  refine ⟨base_count k0.ne' h, ?_⟩
  rintro ⟨q, a⟩ hc
  obtain ⟨hp, _, ha⟩ := h.1 _ hc
  change Nat.Prime q at hp
  change a ∈ roots k at ha
  have nz := letter_ne_zero k0.ne' ha
  have nd : (cycleBag q a).Nodup :=
    Multiset.Nodup.map (cycle_entry_injective hp nz) Finset.univ.nodup
  refine ⟨Multiset.nodup_iff_count_le_one.mp nd _, ?_⟩
  intro h1
  have n : a ^ q ≠ 1 := fun he => h1 (cycle_mem hp nz ((one_pow q).trans he.symm))
  let P (z : ℂ) := 1 < orderOf z ∧ ¬ (orderOf z).Prime
  let R := cycleBag q a
  have exceptional : ∀ z ∈ R.filter (fun z => ¬ P z), z ^ q = a ^ q ∧ (orderOf z).Prime := by
    intro z hz
    obtain ⟨hm, bad⟩ := Multiset.mem_filter.mp hz
    have he := cycle_power hp hm
    have ht : z ^ (q * k) = 1 := by
      rw [pow_mul, he, ← pow_mul, Nat.mul_comm, pow_mul, ha, one_pow]
    have nz1 : z ≠ 1 := by
      rintro rfl
      exact n (he.symm.trans (one_pow _))
    refine ⟨he, Classical.byContradiction fun nh => ?_⟩
    exact bad ⟨nontrivial_order (Nat.mul_pos hp.pos k0) ht nz1, nh⟩
  have small : (R.filter (fun z => ¬ P z)).card ≤ 1 := by
    rw [← Multiset.toFinset_card_of_nodup (nd.filter _)]
    refine Finset.card_le_one.mpr fun x hx y hy => ?_
    obtain ⟨ex, px⟩ := exceptional x (Multiset.mem_toFinset.mp hx)
    obtain ⟨ey, py⟩ := exceptional y (Multiset.mem_toFinset.mp hy)
    exact prime_power_unique px py (ex.trans ey.symm) (fun eq => n (ex.symm.trans eq))
  have size : R.card = q := by simp [R, cycleBag, rowBag]
  have split := congrArg Multiset.card (Multiset.filter_add_not P R)
  rw [Multiset.card_add, size] at split
  change q ≤ (R.filter P).card + 1
  omega

theorem base_cycles_statement : BaseCycles := base_cycles

end ConductorDescent
