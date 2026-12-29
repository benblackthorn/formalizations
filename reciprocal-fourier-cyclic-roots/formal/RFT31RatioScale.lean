module

public import RFT31RatioStatement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.T39Ratio

open BoundaryFibre NinthRoster NinthRoster.CyclicFibre Twin T39Parity

variable {A B : Time → Time → ℂ} {x y : Time → ℂ} {w : Time → ℂ}
  {ω u : ℂ} {s : Bool → ℂ}

/-- Product of letters separated by thirteen positions. -/
noncomputable abbrev pairProd (x : Time → ℂ) (j : Time) := x j * x (j+13)

theorem reciprocalBlock (hx : ∀ j, x j ≠ 0) (b : Bool) (j : Time) :
    block (inverse x) b j * pairProd x j = sign b * block x b j := by
  have h₁ : (x j)⁻¹ * (x j * x (j+13)) = x (j+13) := by
    rw [← mul_assoc,inv_mul_cancel₀ (hx j),one_mul]
  have h₂ : (x (j+13))⁻¹ * (x j * x (j+13)) = x j := by
    rw [mul_comm (x j), ← mul_assoc,inv_mul_cancel₀ (hx (j+13)),one_mul]
  change ((x j)⁻¹ + sign b*(x (j+13))⁻¹)*(x j*x (j+13)) =
    sign b*(x j+sign b*x (j+13))
  rw [add_mul,mul_assoc (sign b),h₁,h₂]
  cases b <;> simp [sign,RF.T41.Fourteen.Newton.JZero.spin]; ring

theorem localProduct (hx : ∀ j, x j ≠ 0) (hy : ∀ j, y j ≠ 0)
    (hs : transports x y s) {b : Bool} {j : Time} (hb : block x b j ≠ 0) :
    pairProd y j = s b ^ 2 * pairProd x j := by
  have h₁ : block y b j = s b * block x b j := congrFun (hs b).1 j
  have h₂ : block (inverse x) b j = s b * block (inverse y) b j := congrFun (hs b).2 j
  apply mul_left_cancel₀ (mul_ne_zero (signNe b) hb)
  calc
    _ = (block (inverse x) b j * pairProd x j) * pairProd y j := by
      rw [reciprocalBlock hx]
    _ = s b * (block (inverse y) b j * pairProd y j) * pairProd x j := by
      rw [h₂]; ring
    _ = _ := by rw [reciprocalBlock hy,h₁]; ring

theorem equalSquares (hx : ∀ j, x j ≠ 0) (hy : ∀ j, y j ≠ 0)
    (hs : transports x y s) (hn : ¬splitRow x) : s false ^ 2 = s true ^ 2 := by
  obtain ⟨j,hj⟩ := not_forall.mp hn
  have h₀ : block x false j ≠ 0 := by
    intro h
    apply hj
    right
    apply eq_neg_of_add_eq_zero_left
    simpa only [block,T39Parity.flip,sign,RF.T41.Fourteen.Newton.JZero.spin,
        Bool.false_eq_true,ite_false,one_mul,add_comm] using h
  have h₁ : block x true j ≠ 0 := by
    intro h
    apply hj
    left
    apply Eq.symm
    apply sub_eq_zero.mp
    simpa [block,sign,RF.T41.Fourteen.Newton.JZero.spin,T39Parity.flip,sub_eq_add_neg] using h
  apply mul_right_cancel₀ (show pairProd x j ≠ 0 from mul_ne_zero (hx j) (hx (j+13)))
  exact (localProduct hx hy hs h₀).symm.trans (localProduct hx hy hs h₁)

end Legendre.Kary.Signed.Laurent.FourierNewton.T39Ratio
