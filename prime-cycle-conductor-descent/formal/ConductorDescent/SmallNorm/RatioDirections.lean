module

public import ConductorDescent.Boundary.Shortage

/-!
# Directions at a fixed ratio

For three blocks a nonzero ratio of order greater than three occurs
in at most two directions. Its inverse is different, and a triangle
would force the ratio or its cube to be one.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary Finset

variable {k n m : ℕ} {h : ℂ}

/-- A nonzero ratio other than any root of unity of order at most three. -/
structure NontrivialRatio (h : ℂ) : Prop where
  nz : h ≠ 0
  ne : h ≠ 1
  diff : h⁻¹ ≠ h
  cube : h ^ 3 ≠ 1

theorem ratio_of_least (hk : 0 < k) (least : 3 < k.minFac)
    (letter : h ∈ roots k) (ne : h ≠ 1) : NontrivialRatio h := by
  have nz := letter_ne_zero hk.ne' letter
  have small (q : ℕ) (qp : q.Prime) (low : q ≤ 3) : h ^ q ≠ 1 := by
    intro eq
    have cop := qp.coprime_iff_not_dvd.mpr fun dv => (low.trans_lt least).not_ge
      (Nat.minFac_le_of_dvd qp.two_le dv)
    exact ne (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes cop
      (orderOf_dvd_of_pow_eq_one eq) (orderOf_dvd_of_pow_eq_one letter)))
  refine ⟨nz, ne, ?_, small 3 Nat.prime_three (by decide)⟩
  intro eq
  apply small 2 Nat.prime_two (by decide)
  rw [pow_two]
  exact (congrArg (· * h) eq.symm).trans (inv_mul_cancel₀ nz)

theorem nontrivial_ratio (hk : 0 < k) (least : 5 = k.minFac)
    (letter : h ∈ roots k) (ne : h ≠ 1) : NontrivialRatio h :=
  ratio_of_least hk (by omega) letter ne

/-- All ordered pairs contributing to one projected ratio. -/
@[expose]
noncomputable def directions (m : ℕ) (a : Fin n → ℂ) (h : ℂ) : Finset (Fin n × Fin n) :=
  (univ ×ˢ univ).filter fun e => a e.1 ^ m / a e.2 ^ m = h

private theorem path (good : NontrivialRatio h) {x y z : ℂ}
    (ny : y ≠ 0) (xy : x / y = h) (yz : y / z = h) : x / z ≠ h ∧ z / x ≠ h := by
  have prod : x / z = h * h := by rw [← div_mul_div_cancel₀ ny, xy, yz]
  constructor
  · intro eq
    exact good.ne (mul_left_cancel₀ good.nz (prod.symm.trans (eq.trans (mul_one _).symm)))
  intro eq
  have inv : h * h = h⁻¹ := by rw [← prod, ← inv_div z x, eq]
  exact good.cube (by rw [pow_succ, pow_two, inv, inv_mul_cancel₀ good.nz])

private theorem missing (good : NontrivialRatio h) {x y z : ℂ}
    (nx : x ≠ 0) (ny : y ≠ 0) (nz : z ≠ 0) :
    (x / y ≠ h ∧ y / x ≠ h) ∨ (y / z ≠ h ∧ z / y ≠ h) ∨ (z / x ≠ h ∧ x / z ≠ h) := by
  by_contra bad
  have a : x / y = h ∨ y / x = h := by
    by_contra! no
    exact bad (.inl no)
  have b : y / z = h ∨ z / y = h := by
    by_contra! no
    exact bad (.inr (.inl no))
  have c : z / x = h ∨ x / z = h := by
    by_contra! no
    exact bad (.inr (.inr no))
  rcases a with a | a <;> rcases b with b | b
  · exact c.elim (path good ny a b).2 (path good ny a b).1
  · exact c.elim (fun e => (path good nx e a).1 b) (fun e => (path good nz e b).1 a)
  · exact c.elim (fun e => (path good nz b e).1 a) (fun e => (path good nx a e).1 b)
  exact c.elim (path good ny b a).1 (path good ny b a).2

/-- At most two directions on three blocks. The phases may repeat. -/
theorem triangle_directions (a : Fin 3 → ℂ) (nz : ∀ i, a i ≠ 0)
    (good : NontrivialRatio h) : (directions m a h).card ≤ 2 := by
  have diag (i : Fin 3) : a i ^ m / a i ^ m ≠ h := by
    rw [div_self (pow_ne_zero _ (nz i))]
    exact good.ne.symm
  have edge (i j : Fin 3) :
      (if a i ^ m / a j ^ m = h then 1 else 0) +
        (if a j ^ m / a i ^ m = h then 1 else 0) ≤ 1 := by
    by_cases eq : a i ^ m / a j ^ m = h
    · have ne : a j ^ m / a i ^ m ≠ h := by rw [← inv_div, eq]; exact good.diff
      simp [ne, eq]
    simp only [eq, ite_false, zero_add]
    split <;> decide
  have e := edge 0 1
  have f := edge 1 2
  have g := edge 2 0
  have no := missing good (pow_ne_zero m (nz 0)) (pow_ne_zero m (nz 1)) (pow_ne_zero m (nz 2))
  rw [directions, card_filter, sum_product]
  simp only [Fin.sum_univ_succ, Finset.sum_empty, Finset.univ_eq_empty, add_zero]
  rcases no with ⟨l, r⟩ | ⟨l, r⟩ | ⟨l, r⟩ <;> simp [l, r, diag] <;> omega

end ConductorDescent.SmallNorm
