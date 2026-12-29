module

public import RFT31IncidenceHeights

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus.Indexed

open ShortRelation
open scoped Classical

variable {n : ℕ} [NeZero n] {ω : ℂ} {x v : ZMod n → ℂ} {d C : ℕ}

/-- Power of the torsion coordinate at a nonanchor label, viewed as a unit. -/
noncomputable abbrev labelPower (F : Frame n) (x : ZMod n → ℂ) (hx : torsion x)
    (D : ℕ) (j : Fin (n - 1)) : ℂˣ :=
  (Units.mk0 (x (F.entry.symm (some j))) (torsion_ne (hx _))) ^ D

theorem coordinate (F : Frame n) (hx : torsion x) (h0 : x 0 = 1) (D : ℕ) (j : ZMod n) :
    (((F.entry j).elim 1 (labelPower F x hx D) : ℂˣ) : ℂ) = x j ^ D := by
  cases he : F.entry j with
  | none =>
    have hj : j = 0 := F.entry.injective (he.trans F.atZero.symm)
    change (1 : ℂ) = x j ^ D
    rw [hj, h0, one_pow]
  | some i =>
    change x (F.entry.symm (some i)) ^ D = x j ^ D
    rw [← he, Equiv.symm_apply_apply]

theorem slot_power (F : Frame n) (hx : torsion x) (h0 : x 0 = 1) (hv : fixedOrder v C)
    (h : ZMod n) (i : Occ n d) :
    (monomial (labelPower F x hx (multiplier n d C)) (slot F h d i) : ℂ) =
      phase x v h d i ^ multiplier n d C := by
  rw [slot, monomial_arrow, Units.val_div_eq_div_val]
  rcases i with j | j | j
  · change (((F.entry (j + h)).elim 1 (labelPower F x hx (multiplier n d C)) : ℂˣ) : ℂ) /
      (((F.entry j).elim 1 (labelPower F x hx (multiplier n d C)) : ℂˣ) : ℂ) =
        (x (j + h) / x j) ^ multiplier n d C
    rw [coordinate F hx h0, coordinate F hx h0, div_pow]
  · change (1 : ℂ) / 1 = (v (j + h) / v j) ^ multiplier n d C
    rw [div_pow, fixed_power hv, fixed_power hv]
  · change (1 : ℂ) / 1 = 1 ^ multiplier n d C
    rw [div_one, one_pow]

theorem row_power (F : Frame n) (hx : torsion x) (h0 : x 0 = 1) (hv : fixedOrder v C)
    (r : Constraint x v d) :
    monomial (labelPower F x hx (multiplier n d C)) (row F r) = 1 := by
  rw [row, monomial_sub]
  apply div_eq_one.mpr
  apply Units.ext
  rw [slot_power F hx h0 hv, slot_power F hx h0 hv, agree_power r C]

end Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus.Indexed
