module

public import RFC2pNewtonGramBound
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.C2pNewton

open scoped BigOperators

variable {R ι α β : Type*} [CommRing R] [Fintype ι]

/-- Multiply the Gram determinant estimates over all embeddings. The
integer exponents use 2t conjugates; no real logarithm or rounding. -/
theorem conjugate_bound {p t d : ℕ} (N : R →* ℕ) (σ : ι → R →+* ℂ)
    (hc : Fintype.card ι = 2*t) (hN : ∀ x, (N x : ℝ) = ∏ i, ‖σ i x‖)
    (M : Matrix (Fin d) (Fin d) R)
    (hM : ∀ i j k, ‖σ i (M j k)‖ = 1) (hd : d ≤ p) :
    N M.det ≤ p^(d*t) := by
  have hb (i : ι) : ‖σ i M.det‖^2 ≤ (p : ℝ)^d := by
    rw [(σ i).map_det]
    exact unit_entry_bound _ (hM i) hd
  have h : ((N M.det : ℝ))^2 ≤ ((p : ℝ)^(d*t))^2 := by
    calc
      _ = ∏ i, ‖σ i M.det‖^2 := by rw [hN, Finset.prod_pow]
      _ ≤ ∏ _i : ι, (p : ℝ)^d :=
        Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun i _ => hb i)
      _ = _ := by
        rw [Finset.prod_const, Finset.card_univ, hc, ← pow_mul, ← pow_mul,
          Nat.mul_comm 2 t, Nat.mul_assoc]
  have h' : (N M.det : ℝ) ≤ (p : ℝ)^(d*t) :=
    (sq_le_sq₀ (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)).mp h
  exact_mod_cast h'

end Legendre.Kary.Signed.C2pNewton
