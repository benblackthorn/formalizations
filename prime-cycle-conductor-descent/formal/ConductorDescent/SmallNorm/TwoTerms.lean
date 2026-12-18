module

public import ConductorDescent.SmallNorm.PrimeSlices

/-!
# Three squared moduli rule out two occupied slices in odd order

With two terms, the squared modulus equation becomes a quadratic in the
quotient of the two phases. The first three powers of a nontrivial quotient
in an odd alphabet are distinct. The leading coefficient must vanish.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary Finset

private theorem quadratic {a b c x y z : ℂ} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (hx : a * x ^ 2 + b * x + c = 0) (hy : a * y ^ 2 + b * y + c = 0)
    (hz : a * z ^ 2 + b * z + c = 0) : a = 0 := by
  have step {t : ℂ} (ne : x ≠ t) (ht : a * t ^ 2 + b * t + c = 0) :
      a * (x + t) + b = 0 := by
    apply (mul_eq_zero.mp (show (x - t) * (a * (x + t) + b) = 0 from ?_)).resolve_left
      (sub_ne_zero.mpr ne)
    linear_combination hx - ht
  apply (mul_eq_zero.mp (show a * (y - z) = 0 from ?_)).resolve_right (sub_ne_zero.mpr yz)
  linear_combination step xy hy - step xz hz

variable {r : ℕ} {β : ℂ}

private theorem unit_product (hr : 0 < r) {u : ℂ} (hu : u ∈ roots r) : u * star u = 1 := by
  rw [star_eq_inv hr.ne' hu, mul_inv_cancel₀ (letter_ne_zero hr.ne' hu)]

private theorem cross_term (hr : 0 < r) {u v a b : ℂ} (hu : u ∈ roots r) (hv : v ∈ roots r)
    (eq : (a * u + b * v) * star (a * u + b * v) = 2) :
    a * star b * (u * star v) ^ 2 + (a * star a + b * star b - 2) * (u * star v) +
      b * star a = 0 := by
  have diag : a * star a + b * star b - 2 + a * star b * (u * star v) +
      b * star a * star (u * star v) = 0 := by
    rw [star_add, star_mul', star_mul'] at eq
    rw [star_mul', star_star]
    linear_combination eq - a * star a * unit_product hr hu - b * star b * unit_product hr hv
  have norm := unit_product hr (letter_product_star hu hv)
  linear_combination (u * star v) * diag - b * star a * norm

private theorem no_pair (ho : Odd r) (hβ : IsPrimitiveRoot β r)
    {i j : Fin r} (ij : i ≠ j) {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (two : ∀ t : ℕ, 0 < t → t ≤ 3 →
      (a * (β ^ t) ^ i.val + b * (β ^ t) ^ j.val) *
        star (a * (β ^ t) ^ i.val + b * (β ^ t) ^ j.val) = 2) : False := by
  let q := β ^ i.val * star (β ^ j.val)
  have hq (t : ℕ) : q ^ t = (β ^ t) ^ i.val * star ((β ^ t) ^ j.val) := by
    dsimp only [q]
    rw [mul_pow, ← star_pow, pow_right_comm β i.val,
      pow_right_comm β j.val]
  have ne (t : ℕ) (cop : t.Coprime r) : q ^ t ≠ 1 := by
    rw [hq, star_eq_inv ho.pos.ne' (letter_pow (letter_pow hβ.pow_eq_one)),
      ← div_eq_mul_inv, Ne, div_eq_one_iff_eq (pow_ne_zero _ (pow_ne_zero _ (hβ.ne_zero
        ho.pos.ne')))]
    exact fun e => ij (Fin.ext ((hβ.pow_of_coprime t cop).pow_inj i.isLt j.isLt e))
  have norm : q * star q = 1 :=
    unit_product ho.pos (letter_product_star (letter_pow hβ.pow_eq_one)
      (letter_pow hβ.pow_eq_one))
  have nz : q ≠ 0 := left_ne_zero_of_mul (norm.trans_ne one_ne_zero)
  have n1 : q ≠ 1 := by simpa using ne 1 (Nat.coprime_one_left _)
  have n2 := ne 2 ho.coprime_two_left
  have d (t u : ℕ) (h : q ^ u ≠ 1) : q ^ t ≠ q ^ (t + u) := by
    rw [pow_add]
    exact fun e => h (mul_left_cancel₀ (pow_ne_zero t nz) (e.symm.trans (mul_one _).symm))
  have eq (t) (ht : 0 < t) (lt : t ≤ 3) :
      a * star b * (q ^ t) ^ 2 + (a * star a + b * star b - 2) * q ^ t + b * star a = 0 := by
    rw [hq]
    exact cross_term ho.pos (letter_pow (letter_pow hβ.pow_eq_one))
      (letter_pow (letter_pow hβ.pow_eq_one)) (two t ht lt)
  have zero := quadratic (d 1 1 (by simpa using n1)) (d 1 2 n2)
    (d 2 1 (by simpa using n1))
    (eq 1 (by decide) (by decide)) (eq 2 (by decide) (by decide)) (eq 3 (by decide) (by decide))
  exact mul_ne_zero ha (star_ne_zero.mpr hb) zero

/-- With support of size at most two, the first three squared moduli force a
single occupied slice. Evaluate the original sum at any multiplier. -/
theorem single_slice (ho : Odd r) (hβ : IsPrimitiveRoot β r) {c : Fin r → ℂ}
    (size : (univ.filter fun i => c i ≠ 0).card ≤ 2)
    (two : ∀ t : ℕ, 0 < t → t ≤ 3 → wave c (β ^ t) * star (wave c (β ^ t)) = 2) :
    ∃ i : Fin r, ∀ η : ℂ, wave c η = c i * η ^ i.val := by
  let s := univ.filter fun i => c i ≠ 0
  have part (η : ℂ) : wave c η = ∑ i ∈ s, c i * η ^ i.val :=
    (sum_filter_of_ne (fun _ _ h => left_ne_zero_of_mul h)).symm
  have pos : 0 < s.card := by
    by_contra! h
    have eq := two 1 (by decide) (by decide)
    simp [part, card_eq_zero.mp (Nat.eq_zero_of_le_zero h)] at eq
  have one : s.card = 1 := by
    by_contra h
    change s.card ≤ 2 at size
    obtain ⟨i, j, ne, split⟩ := card_eq_two.mp (show s.card = 2 by omega)
    have nz (k) (hk : k ∈ s) := (mem_filter.mp hk).2
    apply no_pair ho hβ ne (nz i (by simp [split])) (nz j (by simp [split]))
    intro t ht lt
    simpa only [part, split, sum_pair ne] using two t ht lt
  obtain ⟨i, hi⟩ := card_eq_one.mp one
  exact ⟨i, fun η => by rw [part, hi, sum_singleton]⟩

end ConductorDescent.SmallNorm
