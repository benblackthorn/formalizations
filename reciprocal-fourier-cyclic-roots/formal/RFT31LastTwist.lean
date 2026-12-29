module

public import RFT31LastStatement
public import RFT31GraphFourier
public import Mathlib.RingTheory.RootsOfUnity.Minpoly

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry

open CongruenceTorus

variable {ι : Type} {s : Finset ι} {x : ι → ℕ} {q : ℤ} {ξ : ℂ}

open Polynomial

/-- No division in the residue ring: the twist is taken in characteristic zero. -/
theorem conjugate_eq (hξ : IsPrimitiveRoot ξ conductor)
    (he : (∑ i ∈ s, ξ ^ x i) = (q : ℂ)) (k : ℕ) (hk : k.Coprime conductor) :
    (∑ i ∈ s, (ξ ^ k) ^ x i) = (q : ℂ) := by
  let P : ℤ[X] := ∑ i ∈ s, X ^ x i
  have eval (z : ℂ) : aeval z P = ∑ i ∈ s, z ^ x i := by
    simp only [P, map_sum, map_pow, aeval_X]
  have hQ : aeval ξ (P - (q : ℤ[X])) = 0 := by
    rw [map_sub, eval, map_intCast, he, sub_self]
  obtain ⟨Q, h⟩ :=
    minpoly.isIntegrallyClosed_dvd (hξ.isIntegral (by decide : 0 < conductor)) hQ
  have hz : aeval (ξ ^ k) (P - (q : ℤ[X])) = 0 := by
    rw [h, map_mul, hξ.minpoly_eq_pow_coprime hk, minpoly.aeval, zero_mul]
  rw [map_sub, eval, map_intCast] at hz
  exact sub_eq_zero.mp hz

/-- Product of the indicated powers minus one in each factor. -/
noncomputable abbrev factor (z : ℂ) (L : List ℕ) :=
  (L.map fun a => z ^ a - 1).prod

theorem zero_factor {a : ℕ} {z : ℂ} (L : List ℕ)
    (ha : a ∈ L) (hz : z^a - 1 = 0) : factor z L = 0 := by
  induction L with
  | nil => exact (List.not_mem_nil ha).elim
  | cons b L ih =>
    rw [show factor z (b::L) = (z^b - 1)*factor z L by
      simp only [factor, List.map_cons, List.prod_cons]]
    rcases List.mem_cons.mp ha with h | h
    · rw [← h, hz, zero_mul]
    · rw [ih h, mul_zero]

theorem prime_test {p k : ℕ} (hp : p.Prime) {a : ℕ} (ha : a ∈ steps)
    (he : a*p = conductor) (hξ : IsPrimitiveRoot ξ conductor)
    (h : factor (ξ^k) steps ≠ 0) : k.Coprime p := by
  apply Nat.Coprime.symm
  apply hp.coprime_iff_not_dvd.mpr
  rintro ⟨b, rfl⟩
  have hz : (ξ ^ (p*b)) ^ a - 1 = 0 := by
    rw [pow_mul, pow_flip _ b a, ← pow_mul ξ p a, Nat.mul_comm p a, he,
      hξ.pow_eq_one, one_pow, sub_self]
  apply h
  exact zero_factor steps ha hz

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry
