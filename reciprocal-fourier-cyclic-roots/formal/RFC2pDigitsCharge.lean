module

public import RFC2pNewtonMinorTransfer
public import RFC2pDigitsBlocks
import Mathlib.Algebra.Divisibility.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.C2pNewton.Digits

open scoped BigOperators

noncomputable section

variable {R α β : Type*} [CommRing R] {a b d : ℕ}

/-- Number of whole p-adic digits; the prime is p=2t+1. -/
@[expose] def digits (t : ℕ) : ℕ := t/2 + 1

/-- Lower bound on the degree sum for every intermediate selection. -/
@[expose] def weight (d t : ℕ) : ℕ := d*t - t*(t+1)

theorem budget (d t : ℕ) : d*t ≤ weight d t + (2*t)*digits t := by
  have he : t*(t+1) ≤ (2*t)*digits t := by
    rw [show 2*t*digits t = t*(2*digits t) from by ring]
    exact Nat.mul_le_mul_left _ (by unfold digits; omega)
  unfold weight
  omega

theorem degree_floor (t : ℕ) (g : Fin d → Fin a ⊕ Fin b)
    (hg : Function.Injective g) : weight d t ≤ ∑ i, degree (g i) := by
  have h := degree_bound t g hg
  unfold precision at h
  unfold weight
  omega

/-- We reason about each term of the expansion, not a selected
submatrix with the same indices on both sides of the transfer. -/
theorem restore (t : ℕ) (w z : R)
    (T : Matrix α (Fin a ⊕ Fin b) R) (B : Matrix (Fin a ⊕ Fin b) β R)
    (ht : ∀ i k, (w-1)^degree k ∣ T i k)
    (I : Fin d → α) (J : Fin d → β)
    (hb : ∀ g : Fin d → Fin a ⊕ Fin b, z ∣ (B.submatrix g J).det) :
    (w-1)^weight d t * z ∣ ((T*B).submatrix I J).det := by
  classical
  rw [minor_expansion]
  apply Finset.dvd_sum
  intro g _
  by_cases hg : Function.Injective g
  · have hd : (w-1)^(∑ i, degree (g i)) ∣ ∏ i, T (I i) (g i) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ => ht (I i) (g i)
    exact mul_dvd_mul (dvd_trans (pow_dvd_pow _ (degree_floor t g hg)) hd) (hb g)
  · rw [repeated_zero B g J hg,mul_zero]
    exact dvd_zero _

theorem restored_raw [IsDomain R] (a b t : ℕ) (w z : R) (r u : ℕ → ℕ)
    (v : β → ℕ) (s : β → R) (I : Fin d → Fin a ⊕ Fin b) (J : Fin d → β)
    (hb : ∀ g : Fin d → Fin a ⊕ Fin b, z ∣ ((lifted a b w r u v s).submatrix g J).det) :
    (w-1)^weight d t * z ∣
      ((raw a b (fun i => w ^ r i) (fun i => w ^ u i) v s).submatrix I J).det := by
  rw [factor]
  exact restore t w z _ _ (read_power a b w r u) I J hb

end

end Legendre.Kary.Signed.C2pNewton.Digits
