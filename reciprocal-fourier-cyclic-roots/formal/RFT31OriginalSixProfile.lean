module

public import RFT31OriginalSixJoin
public import RFT31GraphStatement

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot.FaceBridge

open Legendre.Kary.Signed.Laurent.FourierNewton

/-- Identity of labels, not a Fourier reversal. -/
@[expose] def index : ZMod 26 ≃ Label := (ZMod.finEquiv 26).toEquiv.symm

/-- Time permutation by translation by the given position. -/
def plus (j : ZMod 26) : ZMod 26 ≃ ZMod 26 where
  toFun h := j+h
  invFun i := -j+i
  left_inv := by intro h; simp
  right_inv := by intro i; simp

theorem char_ratio {ω : ℂ} (hω : IsPrimitiveRoot ω 26) (k j h : ZMod 26) :
    (ω^k.val)^h.val =
      ω^((index k).val*(index (j+h)).val) / ω^((index k).val*(index j).val) := by
  have ht : (ω^k.val)^26=1 := by
    rw [← pow_mul,Nat.mul_comm k.val 26,pow_mul,hω.pow_eq_one,one_pow]
  have nt := pow_ne_zero k.val (hω.ne_zero (by decide))
  have val_index (i : ZMod 26) : (index i).val = i.val := rfl
  simp only [val_index,pow_mul]
  rw [eq_div_iff (pow_ne_zero j.val nt),← pow_add,Nat.add_comm h.val j.val,ZMod.val_add]
  symm
  calc
    _ = (ω^k.val)^((j.val+h.val)%26) * ((ω^k.val)^26)^((j.val+h.val)/26) := by
      rw [ht,one_pow,mul_one]
    _ = _ := by rw [← pow_mul (ω^k.val) 26 ((j.val+h.val)/26),← pow_add,Nat.mod_add_div]

theorem drop_center {c : ℂ} (nc : c ≠ 0) (a b : ℂ) :
    (c*a)/(c*b) = a/b := by
  rw [div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev]
  linear_combination (a*b⁻¹)*mul_inv_cancel₀ nc

/-- Each lag term uses i=j+h, j, in that order. The centre cancels
only because the same nonzero factor occurs at both time labels. -/
theorem profile_lag {r : Literal} {q ω z c : ℂ} (hω : IsPrimitiveRoot ω 26)
    (nc : c ≠ 0) {x : ZMod 26 → ℂ}
    (physical : ∀ j, x j = c * letter r q z (index j)) (k : ZMod 26) :
    CongruenceTorus.profile ω x k = lagAt r q ω z (index k) := by
  let F (i j : Label) : ℂ :=
    (ω^((index k).val*i.val) / ω^((index k).val*j.val)) *
    (letter r q z i / letter r q z j)
  change (∑ h : ZMod 26, (ω^k.val)^h.val * ∑ j : ZMod 26, x (j+h)/x j) =
    ∑ i : Label, ∑ j : Label, F i j
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  rw [← Equiv.sum_comp index (fun j => ∑ i : Label, F i j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Equiv.sum_comp ((plus j).trans index) (fun i => F i (index j))]
  apply Finset.sum_congr rfl
  intro h _
  rw [physical (j+h),physical j,drop_center nc,char_ratio hω k j h]; rfl

end RFT31.OriginalSix.Pilot.FaceBridge
