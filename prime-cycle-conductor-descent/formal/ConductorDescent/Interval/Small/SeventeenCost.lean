module

public import ConductorDescent.Interval.Small.SeventeenLag
public import ConductorDescent.Interval.Small.Cancellation
import ConductorDescent.Interval.StrictRatios
import ConductorDescent.SmallNorm.PowerMultiplicity

/-!
# Two bounds on the cost of a nonidentity lag between positive rows at seventeen
-/

public section

namespace ConductorDescent.Interval.Small

open Boundary SmallNorm Finset Strict Time Further.Range
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ}

variable {a b c d z : ℂ}

private theorem seven_score (hk : 0 < k) (ha : a ∈ roots k) :
    5 * powerCount 11 1 (cycleBag 7 a) ≤ powerCount 55 1 (cycleBag 7 a) + 4 := by
  rw [count_coprime hk ha (by decide) (by decide), count_coprime hk ha (by decide) (by decide),
    one_pow, show 55 = 11 * 5 from rfl, pow_mul, pow_right_comm (a ^ 11) 5 7]
  by_cases eq : 1 = (a ^ 11) ^ 7
  · rw [ite_eq_left eq, ← eq, one_pow, ite_eq_left rfl]
  rw [ite_eq_right eq]
  omega

private theorem eleven_score (a : ℂ) :
    5 * powerCount 11 1 (cycleBag 11 a) ≤ powerCount 55 1 (cycleBag 11 a) + 44 := by
  rw [count_full (by decide) (dvd_refl _), count_full (by decide) (by decide),
    show 55 = 11 * 5 from rfl, pow_mul]
  split_ifs <;> simp_all

private theorem counts (hk : 0 < k) (h : Packing k X L)
    (allowed : ∀ p ∈ L, p = 5 ∨ p = 7 ∨ p = 11) :
    ∃ i j a : ℕ, L.sum = 5 * i + 7 * j + 11 * a ∧ L.length = i + j + a ∧
      (11 ∈ L → 0 < a) ∧
      (5 * powerCount 11 1 X ≤ powerCount 55 1 X + 4 * j + 44 * a) ∧
      (∀ D : Finset ℂ, D.card ≤ 5 → mass 55 D X + 2 * j ≤ X.card) := by
  induction h with
  | nil => exact ⟨0, 0, 0, by simp [mass, powerCount]⟩
  | @cons q v X L qp qd hv _ ih =>
    obtain ⟨i, j, a, sum, len, occ, old, lim⟩ :=
      ih (fun p hp => allowed p (List.mem_cons_of_mem _ hp))
    have cap (D : Finset ℂ) := mass_le 55 D (cycleBag q v)
    simp only [List.sum_cons, List.length_cons, List.mem_cons, Multiset.card_add,
      powerCount_add, mass_add]
    rcases allowed q (by simp) with rfl | rfl | rfl
    · have eq : 5 * powerCount 11 1 (cycleBag 5 v) = powerCount 55 1 (cycleBag 5 v) := by
        simpa only [one_pow] using kill_cycle hk qp (by decide : Nat.Coprime 5 11) hv 1
      refine ⟨i + 1, j, a, by omega, by omega, fun h => occ (h.resolve_left (by decide)),
        by omega, fun D small => ?_⟩
      have := lim D small
      have := cap D
      omega
    · have := seven_score hk hv
      refine ⟨i, j + 1, a, by omega, by omega, fun h => occ (h.resolve_left (by decide)),
        by omega, fun D small => ?_⟩
      have := lim D small
      have := mass_cycle hk.ne' hv qp qd (by decide : ¬7 ∣ 55) D
      rw [card_cycleBag]
      omega
    have := eleven_score v
    refine ⟨i, j, a + 1, by omega, by omega, by omega, by omega, fun D small => ?_⟩
    have := lim D small
    have := cap D
    omega

variable [Group G] {t : G}

theorem seventeen_cost (ko : Odd k) (least : 5 = k.minFac) (n : Fintype.card G = 17)
    (pair : (A, B) ∈ legendrePairs k G) (l : Double k 5 11 A)
    (r : Double k 5 11 B) (ne : t ≠ 1) :
    let X := rowBag (correctedList A B t)
    ∃ L, Packing k X L ∧
      ((L.length = 6 ∧ 5 * powerCount 11 1 X ≤ powerCount 55 1 X + 44) ∨
       (L.length = 4 ∧ 5 * powerCount 11 1 X ≤ powerCount 55 1 X + 96 ∧ ¬ Cover 55 5 2 X)) := by
  obtain ⟨L, h, size, hit, options⟩ := at_seventeen ko least n pair l r ne
  have cover : Cover 55 5 4 (rowBag (correctedList A B t)) :=
    (l.cover (by decide) (by decide)).corrected (r.cover (by decide) (by decide))
      ko.pos.ne' pair.1 pair.2.1 t
  have allowed (p) (hp : p ∈ L) : p = 5 ∨ p = 7 ∨ p = 11 := by
    obtain ⟨pp, pd, _⟩ := h.part hp
    rcases cover.limit ko.pos.ne' h hp with dv | small
    · rcases pp.dvd_mul.mp (show p ∣ 5 * 11 from dv) with v | v
      · exact .inl ((Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 5)).mp v)
      exact .inr (.inr ((Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 11)).mp v))
    have := small_primes pp (least.trans_le (Nat.minFac_le_of_dvd pp.two_le pd)) (by omega)
    omega
  obtain ⟨i, j, a, sum, len, occ, pay, bound⟩ := counts ko.pos h allowed
  have := occ hit
  refine ⟨L, h, ?_⟩
  rcases options with few | six
  · have four : L.length = 4 := by omega
    have count : j + 3 * a = 8 := by omega
    have two : a = 2 := by omega
    refine .inr ⟨four, by omega, ?_⟩
    rintro ⟨D, small, total⟩
    have := bound D small
    omega
  have count : j + 3 * a = 3 := by omega
  exact .inl ⟨six, by omega⟩

end ConductorDescent.Interval.Small
