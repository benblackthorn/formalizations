module

public import ConductorDescent.Statements.HeightData
import ConductorDescent.Interval.SevenSites.Site
import ConductorDescent.Interval.Parameters
import ConductorDescent.Interval.Weights
import ConductorDescent.Interval.Finish
import ConductorDescent.Boundary.Roots
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Tactic.IntervalCases

/-!
# No primitive motion for the three smaller odd primes

The ordinary descent theorem applies at every power of p.
A moving site’s height would have to be divisible by powers exceeding its magnitude.
-/

public section

namespace ConductorDescent.Interval.SevenSites

open Boundary

universe u

variable {G : Type u} {p : ℕ} {W : G → ℂ} {u : G → ℤ} {a b : Fin 3 → ℤ}

private theorem divides_sites {m : ℕ} (hp : p ≠ 0) {z : ℂ}
    (hz : IsPrimitiveRoot z (p^(m+1))) (hw : IsRow p W)
    (hv : IsRow p fun x => W x * z ^ u x) (x : G) : ((p^m : ℕ) : ℤ) ∣ u x := by
  have ok := root_div (hv x) (hw x)
  rw [mul_div_cancel_left₀ _ (letter_ne_zero hp (hw x))] at ok
  have e : z ^ (u x * (p : ℤ)) = 1 := by rw [zpow_mul, zpow_natCast]; exact ok
  have dvd := (hz.zpow_eq_one_iff_dvd _).mp e
  rw [pow_succ, Nat.cast_mul] at dvd
  obtain ⟨d,hd⟩ := dvd
  exact ⟨d, mul_right_cancel₀ (Int.natCast_ne_zero.mpr hp) (hd.trans (by ring))⟩

variable [Group G] [Fintype G] {P : OrderedRows G} {U : SiteHeights G}

private theorem all_powers (m : ℕ) (hp : p.Prime) (lo : 3 ≤ p) (hi : p < 11)
    (size : Fintype.card G = 4 * p - 1) (ft : FeitThompson G)
    (pair : P ∈ normalizedPairs p G) (A : CycleHeights p P.1 U.1 a)
    (B : CycleHeights p P.2 U.2 b) (pres : PreservesPooledLags P U) :
    (∀ x, ((p^m : ℕ) : ℤ) ∣ U.1 x) ∧ (∀ x, ((p^m : ℕ) : ℤ) ∣ U.2 x) := by
  have greater : 1 < p ^ (m+1) := one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero m)
  have odd := (hp.odd_of_ne_two (by omega)).pow (n := m+1)
  have prime := Nat.minFac_prime greater.ne'
  have least : p = (p^(m+1)).minFac :=
    ((Nat.prime_dvd_prime_iff_eq prime hp).mp
      (prime.dvd_of_dvd_pow (Nat.minFac_dvd _))).symm
  have nz : p ^ (m+1) ≠ 0 := by omega
  let z := root (p^(m+1))
  have hz : IsPrimitiveRoot z (p^(m+1)) := root_primitive _ nz
  have hz' := Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one nz
  have dv : p ∣ p ^ (m+1) := dvd_pow_self _ (Nat.succ_ne_zero m)
  obtain ⟨⟨ha,hb,hf⟩,_,_⟩ := pair
  have ok : rephase P U z ∈ normalizedPairs (p^(m+1)) G :=
    ⟨⟨fun x => root_mul (letter_of_dvd dv (ha x)) (root_zpow hz.pow_eq_one (U.1 x)),
      fun x => root_mul (letter_of_dvd dv (hb x)) (root_zpow hz.pow_eq_one (U.2 x)),
      fun x hx => (pres z hz' x).trans (hf x hx)⟩,
      cycle_sum hp.one_lt A z, cycle_sum hp.one_lt B z⟩
  obtain ⟨r,hr,rdvd,_,_,_,_,_,_,_,desc⟩ :=
    interval_descent _ p G greater odd least (by omega) size.le ft ⟨_,ok.1⟩
  have ex : ¬ ((Nonempty (G ≃* CyclicTime 8) ∧ 15 ∣ p^(m+1)) ∨
      (Fintype.card G = 4 * p - 1 ∧ 11 ≤ p)) := by
    rintro (⟨⟨e⟩,_⟩|⟨_,large⟩)
    · have card := Fintype.card_congr e.toEquiv
      have eight : Fintype.card (CyclicTime 8) = 8 := ZMod.card 8
      omega
    omega
  have eq := (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow rdvd)
  rw [desc ex,eq] at ok
  exact ⟨divides_sites hp.ne_zero hz ha ok.1.1, divides_sites hp.ne_zero hz hb ok.1.2.1⟩

private theorem prime_power {q m : ℕ} (hq : q.Prime) (h : Fintype.card G = q ^ m) :
    Group.IsSolvable G := by
  have : Fact q.Prime := ⟨hq⟩
  have : Group.IsNilpotent G := (IsPGroup.of_card ((Nat.card_eq_fintype_card).trans h)).isNilpotent
  infer_instance

private theorem small_order (hp : p.Prime) (lo : 3 ≤ p) (hi : p < 11)
    (size : Fintype.card G = 4 * p - 1) : FeitThompson G := by
  intro _
  have cases : p = 3 ∨ p = 5 ∨ p = 7 := by
    revert hp
    interval_cases p <;> decide
  rcases cases with rfl | rfl | rfl
  · exact prime_power (q := 11) (m := 1) (by decide) size
  · exact prime_power (q := 19) (m := 1) (by decide) size
  · exact prime_power (q := 3) (m := 3) (by decide) size

/-- At the three smaller odd primes the parameter acts trivially. -/
theorem small_odd (hp : p.Prime) (lo : 3 ≤ p) (hi : p < 11)
    (size : Fintype.card G = 4 * p - 1)
    (pair : P ∈ normalizedPairs p G) (A : CycleHeights p P.1 U.1 a)
    (B : CycleHeights p P.2 U.2 b) (pres : PreservesPooledLags P U) :
    U = 0 ∧ a = 0 ∧ b = 0 := by
  have powers (m) := all_powers m hp lo hi size (small_order hp lo hi size) pair A B pres
  have left (x) : U.1 x = 0 := zero_of_all_powers hp.two_le (fun m => (powers m).1 x)
  have right (x) : U.2 x = 0 := zero_of_all_powers hp.two_le (fun m => (powers m).2 x)
  refine ⟨Prod.ext (funext left) (funext right), ?_, ?_⟩
  · funext i
    obtain ⟨x,hx⟩ := at_slot A i
    exact hx.symm.trans (left x)
  funext i
  obtain ⟨x,hx⟩ := at_slot B i
  exact hx.symm.trans (right x)

end ConductorDescent.Interval.SevenSites
