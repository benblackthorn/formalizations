module

public import RFT31TwinPolynomial
public import RFT31EdgeGauge

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Twin

open BoundaryFibre

variable {I K : Type} [Fintype I] [Fintype K]
  {A B : K → I → ℂ} {w : K → ℂ} {o : I} {x : I → ℂ}
  {k l : K} {q : Slots I}

omit [Fintype K] in
theorem productNe (hx : x ∈ fibre A B w o) (hw : w k ≠ 0) :
    read A x k * read B (inverse x) k ≠ 0 := fun h => hw ((hx.2.2 k).symm.trans h)

omit [Fintype K] in
theorem forwardNe (hx : x ∈ fibre A B w o) (hw : w k ≠ 0) : read A x k ≠ 0 :=
  left_ne_zero_of_mul (productNe hx hw)

omit [Fintype K] in
theorem reverseNe (hx : x ∈ fibre A B w o) (hw : w k ≠ 0) :
    read B (inverse x) k ≠ 0 := right_ne_zero_of_mul (productNe hx hw)

theorem readsInjective (hd : dual A B) : Function.Injective (read A) := by
  intro x y he
  by_contra hn
  apply dual_ne hd (sub_ne_zero.mpr hn)
  funext k
  change (∑ i, A k i * (x i-y i)) = 0
  simp only [mul_sub,Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (congrFun he k)

theorem unique (hd : dual A B) (hl : w l ≠ 0) :
    Set.InjOn (tuple A B (fun _ => l)) (fibre A B w o) := by
  intro x hx y hy he
  have hu : read B (inverse x) l • x = read B (inverse y) l • y := by
    apply readsInjective hd
    funext k
    rw [read_scale,read_scale,mul_comm (read B (inverse x) l),
      mul_comm (read B (inverse y) l)]
    exact congrFun he k
  have h := congrArg (dephase o) hu
  rw [dephase_scale hx (reverseNe hx hl),dephase_scale hy (reverseNe hy hl)] at h
  exact h

theorem oneChart (hd : dual A B) (hw : ∀ k, w k ≠ 0) (l : K)
    (hs : ∀ k, separates A B w o k l) : (fibre A B w o).Finite :=
  (finiteTuple hw (fun _ => l) hs).of_finite_image (unique hd (hw l))

theorem noRadial (hd : dual A B) (hw : ∀ k, w k ≠ 0) (l : K)
    (hn : ∀ q ∈ joint A B w o, radial o q ≠ 0) : (fibre A B w o).Finite :=
  oneChart hd hw l (fun _ q hq hr => (hn q hq hr).elim)

end Legendre.Kary.Signed.Laurent.FourierNewton.Twin
