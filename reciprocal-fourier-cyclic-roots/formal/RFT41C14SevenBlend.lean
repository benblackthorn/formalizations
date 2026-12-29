module

public import RFT41C14SevenClear

public section

/- Centering an ordered product of two periods preserves equality exactly when the frequency
sums match. We then compare every integer coefficient before taking any moment. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Seven
open RF.T41.Fourteen.Newton
open RF.T41.Fourteen.Rows.Four RF.T41.Fourteen.Rows.Five

variable {ψ : ℂ} {Y : Finset I} {r s t u : I}

/-- Double sum over pairs of centred residues with two scale factors. -/
@[expose] def blend {R : Type} [CommRing R] (f : I → R) (Y : Finset I) (c r s : I) :=
  ∑ x ∈ Y, ∑ y ∈ Y, f ((x-c)*r+(y-c)*s)

theorem blend_wave (hp : IsPrimitiveRoot ψ 7) (Y : Finset I) (c r s : I) :
    blend (wave ψ) Y c r s=part (wave ψ) c r Y * part (wave ψ) c s Y := by
  rw [part,part,Finset.sum_mul]
  simp only [blend,join hp,Finset.mul_sum]

private theorem Q_center (hp : IsPrimitiveRoot ψ 7) (Y : Finset I) (c r : I) :
    Q ψ Y r=wave ψ (c*r)*part (wave ψ) c r Y := by
  rw [Q,part,part,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro x _
  rw [← join hp,show (x-0)*r=c*r+(x-c)*r by ring]

theorem same_sum (hp : IsPrimitiveRoot ψ 7) (Y : Finset I) (c : I)
    (sum : r+s=t+u) :
    Q ψ Y r*Q ψ Y s=Q ψ Y t*Q ψ Y u ↔
      blend (wave ψ) Y c r s=blend (wave ψ) Y c t u := by
  have v (a b : I) :
      Q ψ Y a * Q ψ Y b=wave ψ (c*(a+b))*blend (wave ψ) Y c a b := by
    rw [Q_center hp Y c a,Q_center hp Y c b,blend_wave hp,mul_add,join hp]
    ring
  rw [v,v,sum]
  exact ⟨fun e => mul_left_cancel₀ (wave_ne hp _) e,
    fun e => congrArg (fun z => wave ψ (c*(t+u))*z) e⟩

/-- Indicator that the two residues coincide. -/
@[expose] def deposit := @RF.T41.Fourteen.Rows.Five.atKey

theorem deposit_price {R : Type} [CommRing R] (f : I → R) (a : I) :
    (∑ l : I, (deposit l a : R)*f l)=f a := by
  rw [Finset.sum_eq_single a]
  · simp [deposit,atKey]
  · intro i _ ne
    simp [deposit,atKey,ne]
  · simp

theorem blend_price {R : Type} [CommRing R] (f : I → R)
    (Y : Finset I) (c r s : I) :
    (∑ l : I, ((blend (deposit l) Y c r s : ℤ) : R)*f l)=blend f Y c r s := by
  simp only [blend,Int.cast_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro x _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun y _ => deposit_price f _)

theorem compare_blend (hp : IsPrimitiveRoot ψ 7) {c : I}
    (eq : blend (wave ψ) Y c r s=blend (wave ψ) Y c t u)
    {R : Type} [CommRing R] (f : I → R) :
    blend f Y c r s=blend f Y c t u := by
  let A (l : I) := blend (deposit l) Y c r s - blend (deposit l) Y c t u
  have price {K : Type} [CommRing K] (g : I → K) :
      (∑ l : I, (A l : K)*g l)=blend g Y c r s-blend g Y c t u := by
    simp only [A,Int.cast_sub,sub_mul,Finset.sum_sub_distrib,blend_price]
  have mass : (∑ l : I, A l)=0 := by
    simpa [blend] using price (fun _ => (1:ℤ))
  have zero : spec ψ A 1=0 := by
    simp only [spec,mul_one]
    rw [price,eq,sub_self]
  have null := spec_one_aug_zero ψ hp A zero mass
  exact sub_eq_zero.mp ((price f).symm.trans (by simp [null]))

end RF.T41.Fourteen.Rows.Seven
