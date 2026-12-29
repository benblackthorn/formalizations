module

public import RFT31MinorProduct

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus.Indexed

open Matrix

variable {m : ℕ} {ι : Type} {R : ι → Fin m → ℤ}

theorem mono_det (y : Fin m → ℂˣ) (A : Matrix (Fin m) (Fin m) ℤ)
    (h : ∀ i, monomial y (A i) = 1) (k : Fin m) : y k ^ A.det = 1 := by
  have ht := mono_combination y A h (A.adjugate k) Finset.univ
  have he : (fun j => ∑ i, A.adjugate k i * A i j) =
      (fun j => if k = j then A.det else 0) := by
    funext j
    change (A.adjugate * A) k j = _
    rw [Matrix.adjugate_mul]
    change A.det * (1 : Matrix (Fin m) (Fin m) ℤ) k j = _
    rw [Matrix.one_apply]
    split <;> simp
  rw [he, mono_coordinate] at ht
  exact ht

theorem mono_absolute (y : Fin m → ℂˣ) (A : Matrix (Fin m) (Fin m) ℤ)
    (h : ∀ i, monomial y (A i) = 1) (k : Fin m) : y k ^ A.det.natAbs = 1 := by
  have ht := mono_det y A h k
  rw [← zpow_natCast, Int.natCast_natAbs]
  rcases le_total (0 : ℤ) A.det with hpos | hneg
  · rw [abs_of_nonneg hpos, ht]
  · rw [abs_of_nonpos hneg, zpow_neg, ht, inv_one]

end Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus.Indexed
