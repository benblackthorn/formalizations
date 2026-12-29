module

public import RFT41C14SixMarker

public section

/- No classification table of field labels. A triple with mean equal to the missing key is an
entire cube fibre. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Six
open RF.T41.Fourteen.Newton

variable {Y : Finset I} {h : I}

theorem split_three (y3 : Y.card=3) :
    ∃ x y z : I, Y={x,y,z} ∧ x≠y ∧ x≠z ∧ y≠z := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < Y.card by rw [y3]; norm_num)
  have two : (Y.erase x).card=2 := by rw [Finset.card_erase_of_mem hx,y3]
  obtain ⟨y,z,yz,pair⟩ := Finset.card_eq_two.mp two
  have yx := (Finset.mem_erase.mp (show y ∈ Y.erase x by rw [pair]; simp)).1
  have zx := (Finset.mem_erase.mp (show z ∈ Y.erase x by rw [pair]; simp)).1
  exact ⟨x,y,z,by rw [← pair,Finset.insert_erase hx],yx.symm,zx.symm,yz⟩

theorem triple_sum {x y z : I} (eq : Y={x,y,z})
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    (∑ t ∈ Y,t)=x+y+z := by
  have no : x ∉ ({y,z} : Finset I) := by simp [xy,xz]
  have ny : y ∉ ({z} : Finset I) := by simp [yz]
  rw [eq,Finset.sum_insert no,Finset.sum_insert ny,Finset.sum_singleton,add_assoc]

theorem triple_roots {r z w : I} (nr : r≠0) (nz : z≠0) (nw : w≠0)
    (rz : r≠z) (rw' : r≠w) (zw : z≠w) (tot : r+z+w=0) (t : I) :
    t^3=r^3 ↔ t=r ∨ t=z ∨ t=w := by
  have rz2 := distinct_sq rz (fun e => nw (by linear_combination tot - e))
  have rw2 := distinct_sq rw' (fun e => nz (by linear_combination tot - e))
  have zw2 := distinct_sq zw (fun e => nr (by linear_combination tot - e))
  have dz := square_monic nz nr rz2.symm
  have dw := square_monic nw nr rw2.symm
  have sq : z^2+w^2+r^2=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr zw2)
    rw [mul_zero]
    linear_combination dz - dw
  have cp : z*w=r^2 := by
    apply mul_left_cancel₀ (show (2:I)≠0 by decide)
    linear_combination (z+w-r)*tot - sq
  have quad : (t-z)*(t-w)=t^2+r*t+r^2 := by
    linear_combination cp - t*tot
  have cub : t^3-r^3=(t-r)*((t-z)*(t-w)) := by rw [quad]; ring
  rw [← sub_eq_zero,cub,mul_eq_zero,mul_eq_zero,sub_eq_zero,sub_eq_zero,sub_eq_zero]

theorem cube_fibre (y3 : Y.card=3) (out : h ∉ Y) (mid : (∑ x ∈ Y,x)=3*h) :
    ∃ c : I, c ≠ 0 ∧ ∀ x, x ∈ Y ↔ (x-h)^3=c := by
  obtain ⟨x,y,z,eq,xy,xz,yz⟩ := split_three y3
  have xh : x ≠ h := fun e => out (by rw [← e,eq]; simp)
  have yh : y ≠ h := fun e => out (by rw [← e,eq]; simp)
  have zh : z ≠ h := fun e => out (by rw [← e,eq]; simp)
  rw [triple_sum eq xy xz yz] at mid
  have tot : x-h+(y-h)+(z-h)=0 := by linear_combination mid
  have rx : x-h≠y-h := fun e => xy (by linear_combination e)
  have ry : x-h≠z-h := fun e => xz (by linear_combination e)
  have rz : y-h≠z-h := fun e => yz (by linear_combination e)
  refine ⟨(x-h)^3,pow_ne_zero _ (sub_ne_zero.mpr xh),?_⟩
  intro t
  have roots := triple_roots (sub_ne_zero.mpr xh) (sub_ne_zero.mpr yh)
    (sub_ne_zero.mpr zh) rx ry rz tot (t-h)
  rw [roots,eq]
  simp

end RF.T41.Fourteen.Rows.Six
