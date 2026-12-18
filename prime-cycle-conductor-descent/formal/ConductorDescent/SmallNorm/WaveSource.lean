module

import ConductorDescent.Basic.ListIdentities
public import ConductorDescent.SmallNorm.TenCoefficient
public import ConductorDescent.SmallNorm.WaveBounds
import ConductorDescent.Applications.ProjectedEnergy
import ConductorDescent.Interval.Test
import ConductorDescent.Interval.PowerImages

/-!
# Coefficients after removing a large prime

One coefficient per nonidentity lag remains. Inversion conjugates
the coefficients and their total is zero. Raising the rows by a
further power prime to the alphabet raises each coefficient by
that power.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Wave

open Boundary Finset ConductorDescent.Interval

universe u

variable {k q n : ℕ} {G : Type u} [Group G] [Fintype G] {A B L : G → ℂ}

/-- Data attached to one prime and a pair of short rows. -/
structure Source (k q : ℕ) (A B L : G → ℂ) : Prop where
  odd : Odd k
  least : 3 = k.minFac
  prime : q.Prime
  large : 11 ≤ q
  size : Fintype.card G = 10
  pair : (A, B) ∈ legendrePairs k G
  first : ShortRow k (rowBag A)
  second : ShortRow k (rowBag B)
  zero : L 1 = 0
  term : ∀ t, Term k (L t)
  formula : ∀ t, t ≠ 1 →
    ((rowBag (correctedList A B t)).map (· ^ q)).sum = (q : ℂ) * L t

theorem source (ho : Odd k) (least : 3 = k.minFac) (qp : q.Prime) (large : 11 ≤ q)
    (size : Fintype.card G = 10) (pair : (A, B) ∈ legendrePairs k G)
    (first : ShortRow k (rowBag A)) (second : ShortRow k (rowBag B)) :
    ∃ L, Source k q A B L := by
  have one (t : G) : ∃ x, (t = 1 → x = 0) ∧ Term k x ∧
      (t ≠ 1 → ((rowBag (correctedList A B t)).map (· ^ q)).sum = (q : ℂ) * x) := by
    by_cases id : t = 1
    · exact ⟨0, fun _ => rfl, .inl rfl, fun ne => (ne id).elim⟩
    rcases one_coefficient ho least size pair first qp large id with van | ⟨x, hx, eq⟩
    · exact ⟨0, fun _ => rfl, .inl rfl, fun _ => by rw [mul_zero, van]⟩
    exact ⟨x, fun h => (id h).elim, .inr hx, fun _ => eq⟩
  choose L h using one
  exact ⟨L, ho, least, qp, large, size, pair, first, second, (h 1).1 rfl,
    fun t => (h t).2.1, fun t => (h t).2.2⟩

theorem Source.first_unit (h : Source k q A B L) : ‖rowSum (fun x => A x ^ q)‖ = 1 := by
  have large := h.large
  exact (h.first.power_of_coprime
    ((Nat.coprime_primes h.prime (by decide : Nat.Prime 3)).mpr (by omega))
    ((Nat.coprime_primes h.prime (by decide : Nat.Prime 5)).mpr (by omega))).unit

theorem Source.second_unit (h : Source k q A B L) : ‖rowSum (fun x => B x ^ q)‖ = 1 := by
  have large := h.large
  exact (h.second.power_of_coprime
    ((Nat.coprime_primes h.prime (by decide : Nat.Prime 3)).mpr (by omega))
    ((Nat.coprime_primes h.prime (by decide : Nat.Prime 5)).mpr (by omega))).unit

theorem Source.total (h : Source k q A B L) : ∑ t, L t = 0 := by
  classical
  have eq := projected_identity h.odd.pos h.pair.1 h.pair.2.1 q
  rw [h.first_unit, h.second_unit] at eq
  have scaled := sum_congr (s₁ := univ.erase (1 : G)) rfl
    (fun t ht => h.formula t (mem_erase.mp ht).1)
  rw [eq, ← mul_sum] at scaled
  rw [← add_sum_erase _ L (mem_univ 1), h.zero, zero_add]
  apply mul_left_cancel₀ (show (q : ℂ) ≠ 0 by exact_mod_cast h.prime.ne_zero)
  rw [← scaled]
  norm_num

theorem Source.inverse (h : Source k q A B L) (t : G) : L t⁻¹ = star (L t) := by
  by_cases e : t = 1
  · rw [e, inv_one, h.zero, star_zero]
  apply mul_left_cancel₀ (show (q : ℂ) ≠ 0 by exact_mod_cast h.prime.ne_zero)
  have eq := congrArg star (h.formula t e)
  rw [star_mul', star_natCast] at eq
  rw [← h.formula _ (inv_ne_one.mpr e), ← eq, powered_lag, powered_lag,
    autocorrelation_inverse, autocorrelation_inverse,
    star_add, star_add, star_ofNat]

theorem Source.fixed (h : Source k q A B L) {t : G} (inv : t⁻¹ = t) : L t = 0 ∨ L t = 1 := by
  rcases h.term t with e | hx
  · exact .inl e
  have eq := h.inverse t
  rw [inv] at eq
  exact .inr (coprime_roots h.odd.coprime_two_left
    (by rw [sq]; exact (congrArg (L t * ·) eq).trans (mul_star h.odd hx)) hx)

theorem Source.npos (h : Source k q A B L) (cop : n.Coprime k) : 0 < n := by
  by_contra! bad
  have e : n = 0 := by omega
  rw [e, Nat.coprime_zero_left] at cop
  have three : 3 ∣ k := by rw [h.least]; exact Nat.minFac_dvd k
  exact (by decide : ¬3 ∣ 1) (cop ▸ three)

theorem Source.transfer (h : Source k q A B L) (cop : n.Coprime k) {t : G} (ne : t ≠ 1) :
    ((rowBag (correctedList A B t)).map (· ^ (q * n))).sum = (q : ℂ) * L t ^ n := by
  let X := (rowBag (correctedList A B t)).map (· ^ q)
  have row : IsRow k (correctedList A B t) := corrected_row (P := (A, B)) h.pair.1 h.pair.2.1 t
  have legal : AllLetters k X := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hz
    exact letter_pow (letters_rowBag _ row _ ha)
  have form : (rowBag (correctedList A B t)).map (· ^ (q * n)) = X.map (· ^ n) := by
    simp only [X, Multiset.map_map, Function.comp_def, pow_mul]
  rw [form]
  have eq : X.sum = q * L t := h.formula _ ne
  rcases h.term t with miss | letter
  · rw [miss, zero_pow (h.npos cop).ne', mul_zero]
    rw [miss, mul_zero] at eq
    exact (equal_powers h.odd.pos legal (Y := 0) (by simp [AllLetters])
      (by simpa using eq) cop).trans (by simp)
  have valid : AllLetters k (Multiset.replicate q (L t)) := by
    intro z hz
    rw [(Multiset.mem_replicate.mp hz).2]
    exact letter
  rw [equal_powers h.odd.pos legal valid (by simpa [nsmul_eq_mul] using eq) cop]
  simp [nsmul_eq_mul]

end ConductorDescent.SmallNorm.Time.Ten.Wave
