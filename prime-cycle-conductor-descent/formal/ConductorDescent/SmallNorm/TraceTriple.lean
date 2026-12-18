module

import ConductorDescent.Basic.ListIdentities
public import ConductorDescent.SmallNorm.TraceList
public import ConductorDescent.SmallNorm.SevenRows
import ConductorDescent.Interval.PowerImages

/-!
# Trace of the six cross terms from three seventh roots

The projected phases from the three distinct letters remain distinct.
Together with their conjugates they give six letters, with the identity
present at most twice.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary

variable {k q : ℕ} {S : Finset (Fin 7)} {b : ℂ} {E X : Multiset ℂ}

/-- The six terms obtained by multiplying the projected triple by the
opposite phase and adding the conjugate. -/
theorem six_terms (hk : 0 < k) (sd : 7 ∣ k) (size : S.card = 3) (cop : Nat.Coprime 7 q)
    (hb : b ∈ roots k) :
    let z := ((seventhBag S).map (· ^ q)).sum * star (b ^ q)
    ∃ E : Multiset ℂ, AllLetters k E ∧ E.card = 6 ∧ E.count 1 ≤ 2 ∧ E.sum = z + star z := by
  let f := fun i : Fin 7 => (root 7 ^ i.val) ^ q * star (b ^ q)
  let L := S.val.map f
  have letters : AllLetters k L := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hz
    exact letter_product_star (letter_pow (letter_pow (letter_of_dvd sd
      (root_primitive 7 (by decide)).pow_eq_one))) (letter_pow hb)
  have distinct : L.Nodup := by
    apply (Multiset.nodup_map_iff_inj_on S.nodup).mpr
    intro i _ j _ eq
    have nz := star_ne_zero.mpr (pow_ne_zero q (letter_ne_zero hk.ne' hb))
    have e := mul_right_cancel₀ nz eq
    have hr := root_primitive 7 (by decide)
    exact Fin.ext (hr.pow_inj i.isLt j.isLt
      (Interval.equal_powers cop (by decide)
        ((letter_pow (j := i.val) hr.pow_eq_one).trans
          (letter_pow (j := j.val) hr.pow_eq_one).symm) e))
  have sum : L.sum = ((seventhBag S).map (· ^ q)).sum * star (b ^ q) := by
    rw [seventhBag, Multiset.map_map]
    exact Multiset.sum_map_mul_right
  refine ⟨L + L.map star, ?_, ?_, ?_, ?_⟩
  · intro z hz
    rcases Multiset.mem_add.mp hz with h | h
    · exact letters z h
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp h
    change star x ^ k = 1
    rw [← star_pow, letters _ hx, star_one]
  · simp [L, size]
  · rw [Multiset.count_add]
    exact Nat.add_le_add (Multiset.nodup_iff_count_le_one.mp distinct _)
      (Multiset.nodup_iff_count_le_one.mp (distinct.map star_injective) _)
  rw [Multiset.sum_add, sum_map_star, sum]

/-- A deficit of nine cannot be made up by a list of at most twenty-six
letters and these six cross terms. -/
theorem trace_deficit (hk : 0 < k) (least : 7 = k.minFac)
    (hX : AllLetters k X) (len : X.card ≤ 26)
    (hE : AllLetters k E) (size : E.card = 6) (few : E.count 1 ≤ 2)
    (eq : E.sum = 9 + X.sum) : False := by
  let : NeZero k := ⟨hk.ne'⟩
  have same := traceList_shift hE hX 9 (by simpa using eq)
  have low := traceList_low least hX
  have high := traceList_high least hE
  rw [same, Complex.add_re, Complex.natCast_re, size] at high
  have : (X.card : ℝ) ≤ 26 := by exact_mod_cast len
  have : (E.count 1 : ℝ) ≤ 2 := by exact_mod_cast few
  linarith

/-- With constant part twenty-six, all but at most one of the projected
lag values must equal one. -/
theorem trace_many (hk : 0 < k) (least : 7 = k.minFac)
    (hX : AllLetters k X) (len : X.card ≤ 26)
    (hE : AllLetters k E) (size : E.card = 6)
    (eq : X.sum = 26 + E.sum) : 25 ≤ X.count 1 := by
  let : NeZero k := ⟨hk.ne'⟩
  have same := traceList_shift hX hE 26 (by simpa using eq)
  have low := traceList_low least hE
  have high := traceList_high least hX
  rw [same, Complex.add_re, Complex.natCast_re] at high
  rw [size] at low
  have : (X.card : ℝ) ≤ 26 := by exact_mod_cast len
  by_contra! h
  have : (X.count 1 : ℝ) ≤ 24 := by exact_mod_cast (show X.count 1 ≤ 24 by omega)
  linarith

end ConductorDescent.SmallNorm
