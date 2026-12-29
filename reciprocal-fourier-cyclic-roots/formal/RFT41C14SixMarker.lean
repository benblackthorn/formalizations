module

import RFT41C14SixPrice
public import RFT41C14SixKernelPlane

public section

/- For a single long omission at a short marker the determinant supplies a WHOLE-order doubled
coefficient, not just divisibility on one component above two. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Six
open RF.T41.Fourteen.Newton RF.T41.Fourteen.Rows.Four

variable {ψ : ℂ} {P M Y : Finset I} {h i j k n : I}

/-- Two affine exponent maps give the same image of the chosen subset. -/
@[expose] def sameImage (Y : Finset I) (h i j n : I) : Prop :=
  Y.image (exponentAt h i n) = Y.image (exponentAt h j n)

theorem doubled_image (hp : IsPrimitiveRoot ψ 7) (ni : n ≠ i) (nj : n ≠ j)
    (ev : GloballyEven ψ (rowSum ψ Y (atom ψ h i j) n)) :
    sameImage Y h i j n := by
  rw [← diff_wave hp] at ev
  unfold sameImage
  ext z
  have e := even_aug hp _ ev (diff_mass Y h i j n) z
  rw [diff,ticket_inj Y (exp_inj h ni),ticket_inj Y (exp_inj h nj)] at e
  by_cases a : z ∈ Y.image (exponentAt h i n) <;>
    by_cases b : z ∈ Y.image (exponentAt h j n) <;> simp only [a,b] <;>
      norm_num [a,b] at e

theorem zero_image (hp : IsPrimitiveRoot ψ 7) (ni : n ≠ i) (nj : n ≠ j) :
    rowSum ψ Y (atom ψ h i j) n = 0 ↔ sameImage Y h i j n := by
  constructor
  · intro eq
    have z : InOrder ψ 0 := by simpa using integer_order ψ 0
    exact doubled_image hp ni nj ⟨0,z,by rw [eq,mul_zero]⟩
  · intro same
    unfold sameImage at same
    rw [atom_sum hp,packet_image ψ Y h ni,packet_image ψ Y h nj,same,sub_self]

theorem clear_marker (hp : IsPrimitiveRoot ψ 7) (t : I)
    {x y z w : ℂ} (hx : InOrder ψ x) (hy : InOrder ψ y)
    (hz : InOrder ψ z) (hw : InOrder ψ w)
    (det : (7*wave ψ t-2*x)*y+2*z*w=0) :
    GloballyEven ψ y := by
  have three : InOrder ψ 3 := by simpa using integer_order ψ 3
  let u := x*y-z*w
  have hu : InOrder ψ u := order_sub hp (hx.mul hy hp) (hz.mul hw hp)
  refine ⟨u*wave ψ (-t)-3*y,
    order_sub hp (hu.mul (power_order ψ _) hp) (three.mul hy hp),?_⟩
  unfold u
  linear_combination (wave ψ (-t))*det - (7*y)*(wave_cancel hp t)

theorem det01 (hp : IsPrimitiveRoot ψ 7) (one : Pᶜ={h})
    (g : Gaps M i j k) (mn : n ∈ M) :
    borderDet ψ P Y h i j k i n=0 ↔
      sameImage Y h j k n ∧ (sameImage Y h j k i ∨ sameImage Y h i k n) := by
  have ni : n≠i := fun e => g.out.1 (e ▸ mn)
  have nj : n≠j := fun e => g.out.2.1 (e ▸ mn)
  have nk : n≠k := fun e => g.out.2.2 (e ▸ mn)
  let C := rowSum ψ Y (atom ψ h i k)
  let D := rowSum ψ Y (atom ψ h j k)
  have factor : borderDet ψ P Y h i j k i n =
      -2*((7*wave ψ (h*i)-2*C i)*D n+2*D i*C n) := by
    simp only [borderDet,borderEntry,shot,spike hp (apart_from one),
      ite_true,ite_eq_right g.ij,ite_eq_right g.ik,
        ite_eq_right ni,ite_eq_right nj,ite_eq_right nk,C,D]
    ring
  have ci := order_transform hp Y (order_atom hp h i k)
  have dj := order_transform hp Y (order_atom hp h j k)
  have a : D n=0 ↔ sameImage Y h j k n := zero_image hp nj nk
  have b : D i=0 ↔ sameImage Y h j k i := zero_image hp g.ij g.ik
  have c : C n=0 ↔ sameImage Y h i k n := zero_image hp ni nk
  rw [factor]
  constructor
  · intro det
    have eq := (mul_eq_zero.mp det).resolve_left (by norm_num)
    have ev := clear_marker hp (h*i) (ci i) (dj n) (dj i) (ci n) eq
    have same := doubled_image hp nj nk ev
    have dn := a.mpr same
    rw [dn,mul_zero,zero_add,mul_assoc] at eq
    have e := (mul_eq_zero.mp eq).resolve_left (by norm_num)
    exact ⟨same,(mul_eq_zero.mp e).imp b.mp c.mp⟩
  · rintro ⟨same,e⟩
    have dn := a.mpr same
    have prod : D i*C n=0 := mul_eq_zero.mpr (e.imp b.mpr c.mpr)
    rw [dn,mul_zero,mul_assoc,prod]
    ring

end RF.T41.Fourteen.Rows.Six
