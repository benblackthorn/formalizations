module

public import ConductorDescent.Interval.SevenCommon
import ConductorDescent.Interval.ListCycles
import ConductorDescent.Boundary.Slices

/-!
# The three-prime base of the splitting argument

A squarefree alphabet with primes exactly three, five and seven has
the common-slice property under the restrictions on the cubes. Every
other alphabet either uses at most two small primes, has a repeated
small prime, or allows a split at a prime at least eleven.
-/

public section

namespace ConductorDescent.Interval.Triangles

open Boundary Finset

variable {X : Multiset ℂ} {k : ℕ}

theorem split_base (letters : AllLetters 105 X) (van : X.sum = 0)
    (small : X.card ≤ 18) (repeats : X.card = 18 → ¬ X.Nodup)
    {S : Finset ℂ} {θ : ℂ} (h : Restricted S) (nz : θ ≠ 0)
    (sub : ∀ z ∈ X, (θ * z) ^ 3 ∈ S) : Cycles 105 X := by
  have seven := (by decide : Nat.Prime 7)
  have pos := (by decide : 0 < 15)
  obtain ⟨Y, parts, rows, same⟩ := split_coprime seven pos (by decide) letters van
  obtain ⟨u, common⟩ := common_seven h nz sub rows same parts small repeats
  rw [parts]
  exact assemble_slices seven pos Y rows same u common fun i _ le =>
    fifteen_split (fun z hz => rows i z (Multiset.mem_of_le le hz))

theorem split_factor (ko : Odd k) (dv : 3 ∣ k) :
    (∃ q : ℕ, ∀ p : ℕ, p.Prime → p ∣ k → p = 3 ∨ p = q) ∨ k = 105 ∨
    ∃ r m : ℕ, r.Prime ∧ k = r * m ∧ 3 ∣ m ∧ (r ∣ m ∨ 11 ≤ r) := by
  by_cases high : ∃ r : ℕ, r.Prime ∧ 11 ≤ r ∧ r ∣ k
  · obtain ⟨r, rp, large, m, rfl⟩ := high
    have md := ((by decide : Nat.Prime 3).dvd_mul.mp dv).resolve_left
      (fun h => (show 3 ≠ r by omega)
        ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) rp).mp h))
    exact .inr (.inr ⟨r, m, rp, rfl, md, .inr large⟩)
  have primes (p : ℕ) (pp : p.Prime) (pd : p ∣ k) : p = 3 ∨ p = 5 ∨ p = 7 := by
    have lo := odd_ge_three pp (ko.of_dvd_nat pd)
    have lt : p < 11 := by by_contra! h; exact high ⟨p, pp, h, pd⟩
    have test : ∀ i : Fin 11, i.val.Prime → i.val = 2 ∨ i.val = 3 ∨ i.val = 5 ∨
        i.val = 7 := by decide
    specialize test ⟨p, lt⟩ pp
    simp only at test
    omega
  by_cases five : 5 ∣ k
  swap
  · exact .inl ⟨7, fun p pp pd =>
      (primes p pp pd).imp id (fun h => h.resolve_left (fun e => five (e ▸ pd)))⟩
  by_cases seven : 7 ∣ k
  swap
  · exact .inl ⟨5, fun p pp pd =>
      (primes p pp pd).imp id (fun h => h.resolve_right (fun e => seven (e ▸ pd)))⟩
  have all : 105 ∣ k := (by decide : Nat.Coprime 15 7).mul_dvd_of_dvd_of_dvd
    ((by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd dv five) seven
  obtain ⟨m, eq⟩ := all
  by_cases one : m = 1
  · exact .inr (.inl (by rw [eq, one, mul_one]))
  have rp := Nat.minFac_prime one
  obtain ⟨t, ht⟩ := Nat.minFac_dvd m
  have factor : k = m.minFac * (105 * t) :=
    eq.trans ((congrArg (105 * ·) ht).trans (mul_left_comm _ _ _))
  have rd : m.minFac ∣ k := ⟨105 * t, factor⟩
  have small : m.minFac ∣ 105 := by
    rcases primes _ rp rd with e | e | e <;> rw [e] <;> decide
  exact .inr (.inr ⟨m.minFac, 105 * t, rp, factor,
    dvd_mul_of_dvd_left (by decide : 3 ∣ 105) _, .inl (dvd_mul_of_dvd_left small _)⟩)

end ConductorDescent.Interval.Triangles
