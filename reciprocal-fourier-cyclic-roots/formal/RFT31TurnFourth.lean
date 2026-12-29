module

public import RFT31TurnEven

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Ternary

open CongruenceTorus CongruenceTorus.Indexed

variable {n : ℕ} [NeZero n] {K : Subfield ℂ} {ω : ℂ} {B : ZMod n → ℂ}

variable {p g : ℕ} [NeZero p]

theorem even_wave (D : Model K ω B) (hω : IsPrimitiveRoot ω n)
    (hp : sameParity D p) (hn : n = g*p)
    (F : ↥(integers K) → ↥(integers K)) (u : ZMod p) (hu : u ≠ 0) :
    ∃ x, wave ((D.z^g)^u.val) (fun j => F (D.vals j)) = 2 * x := by
  obtain ⟨r,v,hv⟩ := lift_columns D hp F
  let z := (D.z^g)^u.val
  have hz : z ^ p = 1 := by
    unfold z
    rw [pow_flip,← pow_mul D.z g p,← hn,D.frequency hω,one_pow]
  have hs : (∑ s : ZMod p, z^s.val) = 0 := by
    simp only [z,fun s : ZMod p => pow_flip (D.z^g) u.val s.val]
    rw [char_sum_ring D hω hn u,ite_eq_right hu]
  refine ⟨∑ s : ZMod p, z ^ s.val * v s, ?_⟩
  rw [fold_wave _ z hz]
  simp only [hv,mul_add,Finset.sum_add_distrib]
  rw [← Finset.sum_mul,hs,zero_mul,zero_add,Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => mul_left_comm _ _ _

theorem four_weight (D : Model K ω B) (hω : IsPrimitiveRoot ω n)
    (hp : sameParity D p) (hn : n = g*p) (h : 1 < p) :
    ∃ x, readW D (g : ZMod n) = 4*x := by
  have hv : (1 : ZMod p).val = 1 := by
    rw [ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt h]
  have hu : (1 : ZMod p) ≠ 0 := fun hu => Nat.one_ne_zero
    (hv.symm.trans (by rw [hu,ZMod.val_zero]))
  obtain ⟨a,ha⟩ := even_wave D hω hp hn (fun y => y) 1 hu
  rw [hv,pow_one] at ha
  obtain ⟨b,hb⟩ := even_wave D hω hp hn (fun y => y^2) (-1) (neg_ne_zero.mpr hu)
  have he : (D.z^g)^(n-1) = (D.z^g)^(-1 : ZMod p).val := by
    rw [ZMod.neg_val,ite_eq_right hu,hv]
    have hgp : (D.z^g)^p = 1 := by rw [← pow_mul,← hn,D.frequency hω]
    exact inverse_iterate (NeZero.pos p) (dvd_refl p) hgp
      (by rw [Nat.sub_add_cancel (NeZero.pos n),hn]; exact dvd_mul_left p g)
  refine ⟨a*b, ?_⟩
  rw [readW,weight,ZMod.val_natCast,periodic (D.frequency hω),he,ha,hb]
  ring

end Legendre.Kary.Signed.Laurent.FourierNewton.Ternary
