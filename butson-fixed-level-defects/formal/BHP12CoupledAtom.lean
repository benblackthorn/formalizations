module

public import BHP12DirectionProduct
public import BHC5Rectangle
public import BHC5RationalRows
public import Mathlib.Data.Fintype.Prod

import BHT11ClockLane
import Mathlib.Data.Fintype.BigOperators

public section

/- The positive character on one normalized physical atom.
   DirectionLaw.seed uses columns (x,k); the final statement also
   transports to the key-first order (k,x) without swapping rows. -/
noncomputable section

namespace Butson.DirectionLaw.Modes
open Butson.FourierLetter Butson.SheetMeasure
open Butson.PrimeClock
open scoped ComplexConjugate

/-- One row and one column index of the order-`q²` block seed. -/
abbrev Cell (q : ℕ) := Axis q × Axis q
variable {q : ℕ} [NeZero q] {ξ : ℂ}

/-- Normalized Fourier mode supported on a fixed pair of outer indices. -/
@[expose] def atom (ξ : ℂ) (t l h d : ZMod q) (z : Cell q) : ℂ :=
  if z.1.1 = t then
    if z.2.2 = l then (q : ℂ)⁻¹ * tone ξ (h*z.1.2 + d*z.2.1) else 0
  else 0

/-- Recover the new row site by subtracting the scaled frequency in the permuted block. -/
@[expose] def sendT (π : Family q) (u : (ZMod q)ˣ) (t l d : ZMod q) : ZMod q :=
  (π l).symm (π l t - u.inv*d)

/-- Translate the block label by minus the first frequency divided by the twisting unit. -/
@[expose] def sendL (u : (ZMod q)ˣ) (l h : ZMod q) : ZMod q := l-u.inv*h

/-- New second frequency from the two row sites in the arrival block. -/
@[expose] def sendD (π : Family q) (u : (ZMod q)ˣ) (t l h d : ZMod q) : ZMod q :=
  u.val * (π (sendL u l h) t - π (sendL u l h) (sendT π u t l d))

/- The exponent of both entries is the value of u, not u.inv.
   Specialize the signed word character identity to a single coordinate. -/
private theorem signed_pair (hz : IsPrimitiveRoot ξ q) (u : (ZMod q)ˣ)
    (a c : ZMod q) :
    tone ξ a ^ u.val.val * conj (tone ξ c ^ u.val.val) =
      tone ξ (u.val*(a-c)) := by
  let line (x : ZMod q) : Word q 1 := fun _ => x
  have single (x : ZMod q) : wave ξ (line x) (line 1) = tone ξ x := by
    change (∏ _i : Fin 1, tone ξ (x*1)) = _
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one, mul_one]
  have e := PrimeClock.phase hz u (ZMod.natCast_zmod_val u.val)
    (line a) (line c) (line 0) (line 1)
  have diff : line 0 - freq u (line a) (line c) = line (u.val*(a-c)) := by
    funext i
    change 0-u.val*(c-a) = u.val*(a-c)
    ring
  have zero : tone ξ (0 : ZMod q) = 1 := by simp [tone]
  simpa only [diff,single,zero,mul_one] using e

theorem corner (hz : IsPrimitiveRoot ξ q) (π : Family q) (u : (ZMod q)ˣ)
    (s a x k t b y l : ZMod q) :
    rectangle (Cyclo.twist (seed ξ π) u) ((s,a),(x,k)) ((t,b),(y,l)) =
      ((q : ℂ)*q)⁻¹ * tone ξ (u.val *
        ((a-b)*(l-k) + y*(π l s-π l t) + x*(π k t-π k s))) := by
  let pair (m n : ZMod q) :=
    tone ξ m ^ u.val.val * conj (tone ξ n ^ u.val.val)
  have e : u.val * (expo π (s,a) (y,l) - expo π (t,b) (y,l)) +
      u.val * (expo π (t,b) (x,k) - expo π (s,a) (x,k)) =
      u.val * ((a-b)*(l-k) + y*(π l s-π l t) + x*(π k t-π k s)) := by
    simp only [expo]
    ring
  trans ((q : ℂ)*q)⁻¹ * (pair (expo π (s,a) (y,l)) (expo π (t,b) (y,l)) *
      pair (expo π (t,b) (x,k)) (expo π (s,a) (x,k)))
  · simp only [rectangle,Cyclo.twist,seed,Matrix.of_apply,Axis,Fintype.card_prod,
      ZMod.card,Nat.cast_mul,pair]; ring
  · unfold pair
    rw [signed_pair hz,signed_pair hz,← tone_add hz,e]

private theorem restrict_atom (ξ : ℂ) (t l h d : ZMod q) (R : Cell q → ℂ) :
    (∑ z : Cell q, R z * atom ξ t l h d z) =
      ∑ b : ZMod q, ∑ y : ZMod q,
        R ((t,b),(y,l)) * ((q : ℂ)⁻¹ * tone ξ (h*b+d*y)) := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.sum_eq_single t]
  · apply Finset.sum_congr rfl
    intro b _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.sum_eq_single l]
    · simp [atom]
    · intro k _ hk
      simp [atom,hk]
    · simp
  · intro i _ hi
    simp [atom,hi]
  · simp

private theorem split_phase (hz : IsPrimitiveRoot ξ q) (w v z b y : ZMod q)
    (e : w+v = z+b+y) :
    (((q : ℂ)*q)⁻¹ * tone ξ w) * ((q : ℂ)⁻¹ * tone ξ v) =
      ((q : ℂ)*q)⁻¹ * (q : ℂ)⁻¹ * tone ξ z * tone ξ b * tone ξ y := by
  have eq : tone ξ w * tone ξ v = tone ξ z * tone ξ b * tone ξ y := by
    rw [← tone_add hz,e,tone_add hz,tone_add hz]
  trans ((q : ℂ)*q)⁻¹ * (q : ℂ)⁻¹ * (tone ξ w * tone ξ v)
  · ring
  · rw [eq]
    ring

private theorem two_sums (hz : IsPrimitiveRoot ξ q) (z B Y : ZMod q) :
    (∑ b : ZMod q, ∑ y : ZMod q,
      ((q : ℂ)*q)⁻¹ * (q : ℂ)⁻¹ * tone ξ z * tone ξ (B*b) * tone ξ (Y*y)) =
      if Y = 0 then (if B = 0 then (q : ℂ)⁻¹ * tone ξ z else 0) else 0 := by
  simp only [← Finset.mul_sum,← Finset.sum_mul,tone_sum hz]
  by_cases hy : Y = 0
  · by_cases hb : B = 0
    · simp only [ite_eq_left hy,ite_eq_left hb]
      have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
      trans (q : ℂ)⁻¹ * tone ξ z * (((q : ℂ)*q)⁻¹ * ((q : ℂ)*q))
      · ring
      · rw [inv_mul_cancel₀ (mul_ne_zero hq hq),mul_one]
    · simp [hy,hb]
  · simp [hy]

omit [NeZero q] in
private theorem solve_gate (u : (ZMod q)ˣ) (a b c : ZMod q) :
    c-u.val*(a-b) = 0 ↔ b = a-u.inv*c := by
  constructor
  · intro e
    rw [sub_eq_zero.mp e,← mul_assoc,u.inv_val,one_mul,sub_sub_cancel]
  · intro e
    rw [e,sub_sub_cancel,← mul_assoc,u.val_inv,one_mul,sub_self]

theorem on_atom (hz : IsPrimitiveRoot ξ q) (π : Family q) (u : (ZMod q)ˣ)
    (t l h d : ZMod q) :
    (rectangle (Cyclo.twist (seed ξ π) u)).mulVec (atom ξ t l h d) =
      atom ξ (sendT π u t l d) (sendL u l h) h (sendD π u t l h d) := by
  funext z
  obtain ⟨⟨s,a⟩,x,k⟩ := z
  let B := h-u.val*(l-k)
  let Y := d-u.val*(π l t-π l s)
  let A := u.val*(l-k)*a + u.val*(π k t-π k s)*x
  change (∑ z : Cell q,
      rectangle (Cyclo.twist (seed ξ π) u) ((s,a),(x,k)) z * atom ξ t l h d z) =
    if s = sendT π u t l d then
      (if k = sendL u l h then (q : ℂ)⁻¹ * tone ξ (h*a+sendD π u t l h d*x) else 0)
    else 0
  rw [restrict_atom]
  trans ∑ b : ZMod q, ∑ y : ZMod q,
    ((q : ℂ)*q)⁻¹ * (q : ℂ)⁻¹ * tone ξ A * tone ξ (B*b) * tone ξ (Y*y)
  · apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro y _
    rw [corner hz]
    apply split_phase hz
    unfold A B Y
    ring
  rw [two_sums hz]
  have hb : B = 0 ↔ k = sendL u l h := solve_gate u l k h
  have hy : Y = 0 ↔ s = sendT π u t l d := by
    unfold Y sendT
    rw [solve_gate]
    constructor
    · intro e
      simpa only [Equiv.symm_apply_apply] using congrArg (π l).symm e
    · intro e
      rw [e,Equiv.apply_symm_apply]
  by_cases hs : s = sendT π u t l d
  · by_cases hk : k = sendL u l h
    · simp only [ite_eq_left hs,ite_eq_left hk,ite_eq_left (hy.mpr hs),ite_eq_left (hb.mpr hk)]
      have align : u.val*(l-k) = h := (sub_eq_zero.mp (hb.mpr hk)).symm
      unfold A sendD
      rw [align,hs,hk]
    · simp only [ite_eq_left hs,ite_eq_right hk,ite_eq_left (hy.mpr hs),ite_eq_right (mt hb.mp hk)]
  · simp only [ite_eq_right hs,ite_eq_right (mt hy.mp hs)]

end Butson.DirectionLaw.Modes
