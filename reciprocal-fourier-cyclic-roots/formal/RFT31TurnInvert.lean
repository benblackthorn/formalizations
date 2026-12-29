module

public import RFT31TurnFold
public import RFT31TurnRead

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Ternary

open CongruenceTorus CongruenceTorus.Indexed

variable {n : ℕ} [NeZero n] {K : Subfield ℂ} {ω : ℂ} {B : ZMod n → ℂ}

variable {p g : ℕ} [NeZero p] {R : Type*} [CommRing R]

theorem dual_columns (D : Model K ω B) (hω : IsPrimitiveRoot ω n) (hn : n = g*p)
    (x : ZMod n → integers K) (s : ZMod p) :
    (∑ k : ZMod p, ((D.z^g)^k.val)^(-s).val * wave ((D.z^g)^k.val) x) =
      (p : integers K)*column x s := by
  have hp : (D.z ^ g)^p = 1 := by rw [← pow_mul,← hn,D.frequency hω]
  have he (k : ZMod p) : ((D.z^g)^k.val)^p = 1 := by rw [pow_flip,hp,one_pow]
  have expand (k : ZMod p) :
      ((D.z^g)^k.val)^(-s).val * wave ((D.z^g)^k.val) x =
      ∑ t : ZMod p, ((D.z^g)^k.val)^(-s).val *
        (((D.z^g)^k.val)^t.val * column x t) := by
    rw [fold_wave x _ (he k), Finset.mul_sum]
  simp only [expand]
  rw [Finset.sum_comm]
  have hterm (t : ZMod p) :
      (∑ k : ZMod p, ((D.z^g)^k.val)^(-s).val *
        (((D.z^g)^k.val)^t.val * column x t)) =
      (if t + -s = 0 then (p : integers K) else 0) * column x t := by
    rw [← char_sum_ring D hω hn,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [← mul_assoc,mul_comm (((D.z^g)^k.val)^(-s).val),← pow_add,ZMod.val_add,
      periodic (he k)]
  rw [Finset.sum_congr rfl (fun t _ => hterm t)]
  simp [← sub_eq_add_neg,sub_eq_zero,ite_mul]

theorem columns_constant (D : Model K ω B) (hω : IsPrimitiveRoot ω n) (hn : n = g*p)
    (x : ZMod n → integers K) (f : ↥(integers K) →+* R)
    (he : ∀ k : ZMod p, k ≠ 0 → f (wave ((D.z^g)^k.val) x) = 0) (s : ZMod p) :
    (p : R) * f (column x s) = f (∑ j, x j) := by
  rw [← map_natCast f,← map_mul,← dual_columns D hω hn,map_sum]
  rw [Finset.sum_eq_single (0 : ZMod p)]
  · simp [wave]
  · intro k _ hk
    rw [map_mul,he k hk,mul_zero]
  · simp

end Legendre.Kary.Signed.Laurent.FourierNewton.Ternary
