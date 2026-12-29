module

public import RFT31IncidenceRows

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus.Indexed

open Matrix

variable {m : ℕ} {ι : Type} {R : ι → Fin m → ℤ}

theorem mono_add (y : Fin m → ℂˣ) (p q : Fin m → ℤ) :
    monomial y (p + q) = monomial y p * monomial y q := by
  simp only [monomial, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]

theorem mono_scale (y : Fin m → ℂˣ) (p : Fin m → ℤ) (a : ℤ) :
    monomial y (fun j => a * p j) = (monomial y p) ^ a := by
  unfold monomial
  rw [← Finset.prod_zpow]
  refine Finset.prod_congr rfl ?_
  intro j _
  exact zpow_mul' _ _ _

theorem mono_combination (y : Fin m → ℂˣ) (A : Matrix (Fin m) (Fin m) ℤ)
    (h : ∀ i, monomial y (A i) = 1) (c : Fin m → ℤ) (s : Finset (Fin m)) :
    monomial y (fun j => ∑ i ∈ s, c i * A i j) = 1 := by
  induction s using Finset.induction_on with
  | empty => simp [monomial]
  | insert i s hi ih =>
    have he : (fun j => ∑ k ∈ insert i s, c k * A k j) =
        (fun j => c i * A i j) + (fun j => ∑ k ∈ s, c k * A k j) := by
      funext j
      rw [Finset.sum_insert hi, Pi.add_apply]
    rw [he, mono_add, mono_scale y (A i), h, one_zpow, ih, one_mul]

theorem mono_coordinate (y : Fin m → ℂˣ) (k : Fin m) (a : ℤ) :
    monomial y (fun j => if k = j then a else 0) = y k ^ a := by
  rw [monomial, Finset.prod_eq_single k]
  · rw [ite_eq_left rfl]
  · intro j _ hj
    rw [ite_eq_right (Ne.symm hj), zpow_zero]
  · simp

end Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus.Indexed
