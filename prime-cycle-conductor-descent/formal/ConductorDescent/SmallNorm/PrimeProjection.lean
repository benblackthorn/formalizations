module

import ConductorDescent.Basic.ListIdentities
public import ConductorDescent.SmallNorm.ProjectionSize
import ConductorDescent.Boundary.Slices

/-!
# The prime projection estimate without splitting the lag

For a prime occurring once, use the shortest of the equal-sum
slices. The only new case is a two-term slice next to a longer
one. The fourth-power identity bounds its sum. Repeated prime
layers give independent vanishing lists.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary Finset

variable {k m q : ℕ} {X : Multiset ℂ} {F : Fin q → Multiset ℂ}

private theorem ordinary (ho : Odd m) (low : 3 ≤ q) (legal : ∀ i, AllLetters m (F i))
    (same : ∀ i j, (F i).sum = (F j).sum) (len : X.card = ∑ i, (F i).card)
    (small : X.card ≤ 2 * q + 2) (i : Fin q) (least : ∀ a, (F i).card ≤ (F a).card)
    (proj : (X.map (· ^ q)).sum = (q : ℂ) * (F i).sum)
    (gap : X.card = 0 ∨ 3 ≤ X.card) : ProjectionSize q X := by
  have minimum : q * (F i).card ≤ X.card := by
    rw [len]
    simpa using sum_le_sum (s := univ) (f := fun _ => (F i).card)
      (g := fun a => (F a).card) (fun a _ => least a)
  have bound : (F i).card ≤ 2 := by
    by_contra! h
    have := Nat.mul_le_mul_left q h
    omega
  have longer (r : ℕ) (ne : X.card ≠ q * r) : ∃ j, (F j).card ≠ r := by
    by_contra! h
    exact ne (by rw [len]; simp [h])
  have extra (j) := mass_except F i j least
  rw [← len] at extra
  refine ⟨gap, ?_, ?_⟩
  · rw [proj]
    intro nz
    have pos : 0 < (F i).card := Multiset.card_pos.mpr
      (fun h => nz (by rw [h, Multiset.sum_zero, mul_zero]))
    rcases (show (F i).card = 1 ∨ (F i).card = 2 by omega) with one | two
    · by_cases eq : X.card = q
      · exact .inl eq
      obtain ⟨j, diff⟩ := longer 1 (by rwa [mul_one])
      have := (singleton_length ho (legal i) (legal j) (same i j) one).resolve_left diff
      have := extra j
      rw [one, mul_one] at this
      omega
    rw [two] at minimum
    omega
  intro ne
  rw [proj, norm_mul, Complex.norm_natCast]
  apply mul_le_of_le_one_right (Nat.cast_nonneg _)
  rcases (show (F i).card = 0 ∨ (F i).card = 1 ∨ (F i).card = 2 by omega) with
    none | one | two
  · rw [Multiset.card_eq_zero.mp none]
    simp
  · obtain ⟨x, eq⟩ := Multiset.card_eq_one.mp one
    have hx := legal i x (by rw [eq]; simp)
    rw [eq, Multiset.sum_singleton, Complex.norm_eq_one_of_pow_eq_one hx ho.pos.ne']
  obtain ⟨j, diff⟩ := longer 2 (by rwa [mul_comm])
  have large := least j
  have cap := extra j
  rw [two] at cap
  exact double_bound ho (legal i) (legal j) (same i j) two (by omega) (by omega)

private theorem simple (ho : Odd m) (prime : q.Prime) (low : 3 ≤ q) (cop : q.Coprime m)
    (legal : AllLetters (q * m) X) (zero : X.sum = 0) (small : X.card ≤ 2 * q + 2)
    (gap : X.card = 0 ∨ 3 ≤ X.card) : ProjectionSize q X := by
  have pos := Nat.mul_pos prime.pos ho.pos
  obtain ⟨Y, form, letters, equal⟩ := split_coprime prime ho.pos cop legal zero
  let F := fun i => (Y i).map (· ^ q)
  have sums (i j) : (F i).sum = (F j).sum :=
    equal_powers ho.pos (letters i) (letters j) (equal i j) cop
  have len : X.card = ∑ i, (F i).card := by
    simpa [F] using weight_of_slices Y _ form
  have sub (i) : AllLetters m (F i) := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hz
    exact letter_pow (letters _ _ hx)
  obtain ⟨i, _, least⟩ := exists_min_image univ (fun j => (F j).card)
    ⟨⟨0, prime.pos⟩, mem_univ _⟩
  have letter : root (q * m) ^ m ∈ roots q := by
    change (root (q * m) ^ m) ^ q = 1
    rw [← pow_mul, mul_comm m q, (root_primitive _ pos.ne').pow_eq_one]
  exact ordinary ho low sub sums len small i (fun a => least a (mem_univ a))
    (projection_wave letter form (fun j => sums j i)) gap

/-- This bound applies even if the original vanishing sum has
no decomposition into prime cycles. -/
theorem prime_projection (ho : Odd k) (prime : q.Prime) (low : 3 ≤ q)
    (legal : AllLetters k X) (zero : X.sum = 0) (small : X.card ≤ 2 * q + 2) :
    ProjectionSize q X := by
  induction k using Nat.strong_induction_on generalizing X with
  | ind k ih =>
    have gap := vanishing_length ho legal zero
    by_cases dv : q ∣ k
    swap
    · have vanish := equal_powers ho.pos legal (Y := 0) (by simp [AllLetters])
        (by simpa using zero) (prime.coprime_iff_not_dvd.mpr dv)
      simp only [Multiset.map_zero, Multiset.sum_zero] at vanish
      exact ⟨gap, by simp [vanish], by simp [vanish]⟩
    obtain ⟨m, rfl⟩ := dv
    have mo := ho.of_dvd_nat (Nat.dvd_mul_left m q)
    by_cases d : q ∣ m
    swap
    · exact simple mo prime low (prime.coprime_iff_not_dvd.mpr d) legal zero small gap
    obtain ⟨Y, parts, letters, sums⟩ := split_repeated prime mo.pos d legal zero
    have lt : m < q * m := by simpa using Nat.mul_lt_mul_of_pos_right prime.one_lt mo.pos
    rw [parts] at small ⊢
    apply projection_union _ _ _ small
    intro i
    have cap := (Multiset.card_le_card (column_le (F := Y) parts i)).trans
      (show X.card ≤ 2 * q + 2 by rwa [parts])
    rw [Multiset.card_map] at cap
    apply (ih m lt mo (letters i) (sums i) cap).scale
    exact Complex.norm_eq_one_of_pow_eq_one
      (letter_pow (root_primitive _ ho.pos.ne').pow_eq_one) ho.pos.ne'

end ConductorDescent.SmallNorm
