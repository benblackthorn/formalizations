module

public import RFC2pDigitsNorm
public import RFC2pDigitsVisible

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.C2pNewton.Digits

open scoped BigOperators

noncomputable section

open scoped NumberField

variable {K : Type*} [Field K] [NumberField K]
variable {p t d a b : ℕ} [Fact p.Prime] [IsCyclotomicExtension {p} ℚ K]
variable {w : K} {β : Type*} [Fintype β]

/-- No upper bound on either mask size. The threshold d, not the
number of rows or columns, must be strictly below p. -/
theorem proper_test (hw : IsPrimitiveRoot w p)
    (ht : p = 2*t+1) (hd : 0 < d) (hlt : d < p)
    (r u : ℕ → ℕ) (v l : β → ℕ)
    (ha : Function.Injective (points a hw.toInteger r))
    (hb : Function.Injective (points b hw.toInteger u))
    (φ : (𝓞 K) →+* ℂ) (hφ : Function.Injective φ) :
    d ≤ ((raw a b (fun i => hw.toInteger ^ r i) (fun i => hw.toInteger ^ u i)
      v (fun j => (-1)^l j)).map φ).rank ↔
    Visible ((lifted a b hw.toInteger r u v (fun j => (-1)^l j)).map
      (project ((p : 𝓞 K)^digits t))) d := by
  constructor
  · intro hr
    obtain ⟨I,J,h⟩ := (rank_test _).mp hr
    by_contra hn
    have hdiv := restored_raw a b t hw.toInteger ((p : 𝓞 K)^digits t)
      r u v (fun j => (-1)^l j) I J (fun g => hidden hn g J)
    have hz := proper_zero hw ht hd hlt _
      (fun σ i j => raw_absolute hw r u v l σ (I i) (J j)) hdiv
    apply h
    rw [← φ.map_det_submatrix]
    exact (congrArg φ hz).trans (map_zero φ)
  · intro h
    rw [rank_map _ r u v (fun j => (-1)^l j) ha hb φ hφ]
    exact visible_le _ _ φ hφ h

omit [Fintype β] [NumberField K] [IsCyclotomicExtension {p} ℚ K] in
/-- The scalar quotient calculation may be made before building
the matrix. It agrees entrywise, not just on the determinant. -/
theorem proper_table (hw : IsPrimitiveRoot w p)
    (a b t : ℕ) (r u : ℕ → ℕ) (v l : β → ℕ) :
    let ρ := project ((p : 𝓞 K)^digits t)
    (lifted a b hw.toInteger r u v (fun j => (-1)^l j)).map ρ =
      lifted a b (ρ hw.toInteger) r u v (fun j => (-1)^l j) := by
  dsimp only
  rw [map_lifted]
  simp [Function.comp_def]

end

end Legendre.Kary.Signed.C2pNewton.Digits
