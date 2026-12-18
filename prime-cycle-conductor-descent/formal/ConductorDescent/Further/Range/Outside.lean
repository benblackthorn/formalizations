module

public import ConductorDescent.Further.Range.Directions
import ConductorDescent.Interval.PowerImages

/-!
# Separation of the outside length

After taking powers, surviving cycles of distinct prime lengths have
at most one value in common. We need the conclusion both for a prime
exponent and for the product of two different prime exponents.
-/

public section

namespace ConductorDescent.Further.Range

open Boundary ConductorDescent.Interval

universe u

variable {k p q r h : ℕ} {G : Type u} {A B : G → ℂ} {X Y : Multiset ℂ}

open Finset

variable {d j : ℕ} {S T F : Finset ℂ}

theorem survives (hk : k ≠ 0) (qp : q.Prime) (ne : ¬ q ∣ d) {a : ℂ} (ha : a ∈ roots k) :
    (powerImage d (cycleBag q a)).card = q := by
  have nd : (cycleBag q a).Nodup :=
    Multiset.Nodup.map (cycle_entry_injective qp (letter_ne_zero hk ha)) univ.nodup
  have inj : ((cycleBag q a).map (· ^ d)).Nodup := by
    refine (Multiset.nodup_map_iff_inj_on nd).mpr fun x hx y hy e => ?_
    exact equal_powers (qp.coprime_iff_not_dvd.mpr ne) qp.pos
      ((cycle_power qp hx).trans (cycle_power qp hy).symm) e
  rw [powerImage, Multiset.toFinset_card_of_nodup inj, Multiset.card_map, card_cycleBag]

theorem powers_mono (d : ℕ) (sub : Y ≤ X) : powerImage d Y ⊆ powerImage d X := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hz)
  exact Multiset.mem_toFinset.mpr (Multiset.mem_map_of_mem _ (Multiset.mem_of_le sub hx))

theorem force_prime (hk : k ≠ 0) (least : p = k.minFac)
    (few : (powerImage d X).card < p)
    (qp : q.Prime) (qd : q ∣ k) {a : ℂ} (ha : a ∈ roots k) (sub : cycleBag q a ≤ X) :
    q ∣ d := by
  by_contra bad
  have bound := (card_le_card (powers_mono d sub)).trans_lt few
  rw [survives hk qp bad ha, least] at bound
  exact (Nat.not_lt.mpr (Nat.minFac_le_of_dvd qp.two_le qd)) bound

theorem one_outside (ko : Odd k) (least : p = k.minFac)
    (few : (powerImage d X).card ≤ 2 * p)
    (qp : q.Prime) (qd : q ∣ k) (nq : ¬ q ∣ d)
    (rp : r.Prime) (rd : r ∣ k) (nr : ¬ r ∣ d)
    {a b : ℂ} (ha : a ∈ roots k) (hb : b ∈ roots k)
    (sa : cycleBag q a ≤ X) (sb : cycleBag r b ≤ X) : q = r := by
  by_contra diff
  let U := powerImage d (cycleBag q a)
  let V := powerImage d (cycleBag r b)
  have meet : (U ∩ V).card ≤ 1 := by
    refine card_le_one.mpr fun x hx y hy => ?_
    have value (s : ℕ) (sp : s.Prime) (c z : ℂ) (hz : z ∈ powerImage d (cycleBag s c)) :
        z ^ s = (c ^ s) ^ d := by
      obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hz)
      rw [pow_right_comm, cycle_power sp hw]
    exact equal_powers ((Nat.coprime_primes qp rp).mpr diff) qp.pos
      ((value q qp a x (mem_inter.mp hx).1).trans (value q qp a y (mem_inter.mp hy).1).symm)
      ((value r rp b x (mem_inter.mp hx).2).trans (value r rp b y (mem_inter.mp hy).2).symm)
  have low := Nat.minFac_le_of_dvd qp.two_le qd
  have high := Nat.minFac_le_of_dvd rp.two_le rd
  obtain ⟨i, hi⟩ := ko.of_dvd_nat qd
  obtain ⟨j, hj⟩ := ko.of_dvd_nat rd
  have cap := (card_le_card (union_subset (powers_mono d sa) (powers_mono d sb))).trans few
  change (U ∪ V).card ≤ 2 * p at cap
  have := card_union_add_card_inter U V
  have cu : U.card = q := survives ko.pos.ne' qp nq ha
  have cv : V.card = r := survives ko.pos.ne' rp nr hb
  omega


end ConductorDescent.Further.Range
