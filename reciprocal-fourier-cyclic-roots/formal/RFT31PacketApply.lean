module

public import RFT31PacketLag
public import RFT31CirclePrinted

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29

open CongruenceTorus CongruenceTorus.Indexed

variable {u t : ℂ} {p h : ℕ}

theorem sixth (hu : IsPrimitiveRoot u 3) (p : ℕ) (j : ZMod 26) : start p u j ^ 6 = 1 :=
  enlarged (show start p u j ^ 3 = 1 by rw [start, pow_flip u, hu.pow_eq_one, one_pow])
    (by decide)

theorem apply_at {w : ℕ × ℕ} (hu : IsPrimitiveRoot u 3) (hw : through w 25 = true)
    (ht : IsOfFinOrder t) :
    (mateFibre (shore w.1 u t)).Finite ∧ (mateFibre (shore w.2 u t)).Finite := by
  refine signed_heights _ _ _ _ _ _ (sixth hu w.1) (sixth hu w.2)
    (bounds w.1) (bounds w.2) ?_ t ht
  intro z hz
  exact legal hu hw (torsion_ne (isOfFinOrder_iff_pow_eq_one.mpr ⟨6, by decide, hz⟩))

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29
