module

public import RFT41C14SixPriceFine

public section

/- The fourth-moment identity forces the translated triple to have zero sum. Neither p₁ nor p₂
is divided out. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Six
open RF.T41.Fourteen.Newton

variable {r z w : I} {Y : Finset I} {h : I}

/-- Equality between the squared second moment and the product of first and third moments. -/
def fourthTest (r z w : I) : Prop :=
  (r^2+z^2+w^2)^2=(r+z+w)*(r^3+z^3+w^3)

theorem no_minus_sq (nr : r≠0) (nw : w≠0) : r^2+w^2≠0 := by
  intro eq
  have er : r^6=1 := ZMod.pow_card_sub_one_eq_one nr
  have ew : w^6=1 := ZMod.pow_card_sub_one_eq_one nw
  apply (show (2:I)≠0 by decide)
  linear_combination (r^4-r^2*w^2+w^4)*eq - er - ew

theorem no_opposite (nr : r≠0) (nw : w≠0) (test : fourthTest r z w) :
    r+z≠0 := by
  intro eq
  have e : z= -r := by linear_combination eq
  unfold fourthTest at test
  rw [e] at test
  apply mul_ne_zero (mul_ne_zero (show (4:I)≠0 by decide) (pow_ne_zero 2 nr))
    (no_minus_sq nr nw)
  linear_combination test

theorem cube_sum_live (nr : r≠0) (nz : z≠0) (nw : w≠0) :
    r^3+z^3+w^3≠0 := by
  intro eq
  have er : r^6=1 := ZMod.pow_card_sub_one_eq_one nr
  have ez : z^6=1 := ZMod.pow_card_sub_one_eq_one nz
  have ew : w^6=1 := ZMod.pow_card_sub_one_eq_one nw
  have first : 2*r^3*z^3+1=0 := by
    linear_combination (r^3+z^3-w^3)*eq - er - ez + ew
  apply (show (3:I)≠0 by decide)
  linear_combination (2*r^3*z^3-1)*first - (4*z^6)*er - 4*ez

theorem fourth_mean (nr : r≠0) (nz : z≠0) (nw : w≠0)
    (rz : r≠z) (rw' : r≠w) (zw : z≠w) (test : fourthTest r z w) :
    r+z+w=0 := by
  have rz2 := distinct_sq rz (no_opposite nr nw test)
  have rw2 := distinct_sq rw' (no_opposite (z := w) nr nz (by
    unfold fourthTest at test ⊢
    linear_combination test))
  have zw2 := distinct_sq zw (no_opposite (z := w) nz nr (by
    unfold fourthTest at test ⊢
    linear_combination test))
  have dz := square_monic nz nr rz2.symm
  have dw := square_monic nw nr rw2.symm
  have sq : r^2+z^2+w^2=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr zw2)
    rw [mul_zero]
    linear_combination dz - dw
  unfold fourthTest at test
  rw [sq,zero_pow (by decide : (2:ℕ)≠0)] at test
  exact (mul_eq_zero.mp test.symm).resolve_right (cube_sum_live nr nz nw)

theorem necessary_mean (y3 : Y.card=3) (out : h ∉ Y)
    (test : powerY Y h 2 ^ 2 = powerY Y h 1 * powerY Y h 3) :
    (∑ x ∈ Y,x)=3*h := by
  obtain ⟨x,y,z,eq,xy,xz,yz⟩ := split_three y3
  have xh : x≠h := fun e => out (by rw [← e,eq]; simp)
  have yh : y≠h := fun e => out (by rw [← e,eq]; simp)
  have zh : z≠h := fun e => out (by rw [← e,eq]; simp)
  have pow (d : ℕ) : powerY Y h d=(x-h)^d+(y-h)^d+(z-h)^d := by
    have no : x ∉ ({y,z} : Finset I) := by simp [xy,xz]
    have ny : y ∉ ({z} : Finset I) := by simp [yz]
    unfold powerY RF.T41.Fourteen.Rows.Seven.moment
    rw [eq,Finset.sum_insert no,Finset.sum_insert ny,Finset.sum_singleton,add_assoc]
  rw [pow 2,pow 1,pow 3,pow_one,pow_one,pow_one] at test
  have a : x-h≠y-h := fun e => xy (by linear_combination e)
  have b : x-h≠z-h := fun e => xz (by linear_combination e)
  have c : y-h≠z-h := fun e => yz (by linear_combination e)
  have mid := fourth_mean (sub_ne_zero.mpr xh) (sub_ne_zero.mpr yh)
    (sub_ne_zero.mpr zh) a b c test
  rw [triple_sum eq xy xz yz]
  linear_combination mid

end RF.T41.Fourteen.Rows.Six
