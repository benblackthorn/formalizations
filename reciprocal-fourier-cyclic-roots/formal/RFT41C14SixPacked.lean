module

import RFT41C14SixPrice
public import RFT41C14SixZeroOne

public section

/- Integer cyclic convolution. Agreement of two product prices is used ONLY with matching
integer augmentations. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Six
open RF.T41.Fourteen.Newton RF.T41.Fourteen.Rows.Four

variable {ψ : ℂ} {R : Type*} [CommRing R]

/-- Additive convolution of the two coefficient lists on the seven residues. -/
@[expose] def paired (f g : I → ℤ) (z : I) : ℤ :=
  ∑ x : I, ∑ y : I, f x * g y * keyPrice (x+y) z

theorem paired_apply (f g : I → ℤ) (w : I → R) :
    (∑ z : I, (paired f g z : R) * w z) =
      ∑ x : I, ∑ y : I, (f x : R) * (g y : R) * w (x+y) := by
  simp only [paired,Int.cast_sum,Int.cast_mul,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro x _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro y _
  rw [Finset.sum_eq_single (x+y)]
  · simp [keyPrice]
  · intro z _ ne
    simp [keyPrice,ne]
  · simp

theorem paired_mass (f g : I → ℤ) :
    (∑ z, paired f g z)=(∑ x, f x)*(∑ y, g y) := by
  have e := paired_apply f g (fun _ => (1 : ℤ))
  rw [Finset.sum_mul]
  simpa [Finset.mul_sum] using e

theorem paired_spec (hp : IsPrimitiveRoot ψ 7) (f g : I → ℤ) :
    spec ψ (paired f g) 1 = spec ψ f 1 * spec ψ g 1 := by
  simp only [spec,mul_one]
  rw [paired_apply f g (wave ψ),Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro x _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro y _
  rw [join hp]
  ring

theorem paired_injective (hp : IsPrimitiveRoot ψ 7) {f g v w : I → ℤ}
    (aug : (∑ x, f x)*(∑ y, g y)=(∑ x, v x)*(∑ y, w y))
    (eq : spec ψ f 1 * spec ψ g 1 = spec ψ v 1 * spec ψ w 1) :
    paired f g = paired v w := by
  let p := fun z => paired f g z - paired v w z
  have val : spec ψ p 1=0 := by
    unfold p
    rw [spec_subtract,paired_spec hp,paired_spec hp,eq,sub_self]
  have mass : (∑ z,p z)=0 := by
    unfold p
    rw [Finset.sum_sub_distrib,paired_mass,paired_mass,aug,sub_self]
  funext z
  exact sub_eq_zero.mp (spec_one_aug_zero ψ hp p val mass z)

/-- Moment of the coefficient list about a chosen residue. -/
@[expose] def moment (f : I → ℤ) (a : I) (k : ℕ) : I := ∑ z : I, (f z : I)*(z-a)^k

theorem paired_monomial (f g : I → ℤ) (a b : I) (i j : ℕ) :
    moment f a i * moment g b j =
      ∑ x : I, ∑ y : I, (f x : I)*(g y : I)*(x-a)^i*(y-b)^j := by
  unfold moment
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro x _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro y _
  ring

theorem paired_fourth (f g : I → ℤ) (a b : I) :
    moment (paired f g) (a+b) 4 =
      (moment f a 4 * moment g b 0) + 4*(moment f a 3 * moment g b 1) +
      6*(moment f a 2 * moment g b 2) + 4*(moment f a 1 * moment g b 3) +
      (moment f a 0 * moment g b 4) := by
  change (∑ z : I, (paired f g z : I)*(z-(a+b))^4) = _
  rw [paired_apply f g (fun z => (z-(a+b))^4)]
  simp only [paired_monomial,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro x _
  refine Finset.sum_congr rfl ?_
  intro y _
  ring

end RF.T41.Fourteen.Rows.Six
