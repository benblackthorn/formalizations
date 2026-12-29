module

public import RFT41C14SixBorder

public section

/- Exact spectra and the unit obstruction in the whole integral order. Neither a split factor
nor a field mod two is used. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Six
open RF.T41.Fourteen.Newton
open RF.T41.Fourteen.Rows.Four RF.T41.Fourteen.Rows.Capacity

variable {ψ : ℂ} {P Y : Finset I} {h i j k : I}

theorem all_waves (hp : IsPrimitiveRoot ψ 7) :
    (∑ t : I, wave ψ t) = 0 := by
  have h : (∑ t : I, wave ψ t) * wave ψ 1 = ∑ t : I, wave ψ t := by
    rw [Finset.sum_mul]
    refine Finset.sum_bij (fun t _ => t+1) (by simp) ?_ ?_ ?_
    · intro x _ y _ e
      exact add_right_cancel e
    · intro x _
      exact ⟨x-1,Finset.mem_univ _,sub_add_cancel _ _⟩
    · intro x _
      exact (join hp x 1).symm
  have ne : wave ψ 1 ≠ 1 := by
    have a := distinct hp (one_ne_zero : (1:I) ≠ 0)
    simpa only [wave,ZMod.val_zero,pow_zero] using a
  have m : (∑ t : I, wave ψ t) * (wave ψ 1 - 1) = 0 := by
    rw [mul_sub,h,mul_one,sub_self]
  exact (mul_eq_zero.mp m).resolve_right (sub_ne_zero.mpr ne)

theorem full_packet (hp : IsPrimitiveRoot ψ 7) (h i t : I) :
    packet ψ Finset.univ h i t = if t=i then 7*wave ψ (h*i) else 0 := by
  by_cases e : t=i
  · subst t
    have size : (Finset.univ : Finset I).card = 7 := by
      rw [Finset.card_univ]
      exact ZMod.card 7
    rw [ite_eq_left rfl]
    simp only [packet,exp_const,Finset.sum_const,size,nsmul_eq_mul,Nat.cast_ofNat]
  · have all : Finset.univ.image (exponentAt h i t) = Finset.univ := by
      ext y
      obtain ⟨x,rfl⟩ := Finite.surjective_of_injective (exp_inj h e) y
      exact ⟨fun _ => Finset.mem_univ _,
        fun _ => Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩⟩
    rw [ite_eq_right e,packet_image ψ _ h e,all,all_waves hp]

theorem spike (hp : IsPrimitiveRoot ψ 7) (hole : ∀ x, x ∈ P ↔ x ≠ h)
    (i k t : I) :
    rowSum ψ P (atom ψ h i k) t =
      (if t=i then 7*wave ψ (h*i) else 0) -
      (if t=k then 7*wave ψ (h*k) else 0) := by
  have off (x : I) (_ : x ∈ (Finset.univ : Finset I)) (out : x ∉ P) :
      atom ψ h i k x = 0 := by
    have xh := not_ne_iff.mp (mt (hole x).mpr out)
    subst x
    simp [atom]
  rw [← trim ψ _ (Finset.subset_univ P) off,atom_sum hp,full_packet hp,full_packet hp]

/-- No inversion in the order: if the determinant were zero then twice
    an integral element would equal one. -/
theorem odd_block (hp : IsPrimitiveRoot ψ 7) (s t : I)
    {x y z w : ℂ} (hx : InOrder ψ x) (hy : InOrder ψ y)
    (hz : InOrder ψ z) (hw : InOrder ψ w) :
    (7*wave ψ s - 2*x) * (7*wave ψ t - 2*y) - (0-2*z)*(0-2*w) ≠ 0 := by
  intro bad
  let a := wave ψ s
  let b := wave ψ t
  let C := 7*a*y + 7*b*x - 2*x*y + 2*z*w - 24*(a*b)
  have oa : InOrder ψ a := power_order ψ _
  have ob : InOrder ψ b := power_order ψ _
  have o7 : InOrder ψ 7 := by simpa using integer_order ψ 7
  have o2 : InOrder ψ 2 := by simpa using integer_order ψ 2
  have o24 : InOrder ψ 24 := by simpa using integer_order ψ 24
  have oC : InOrder ψ C :=
    order_sub hp ((order_sub hp
      ((((o7.mul oa hp).mul hy hp)).add ((o7.mul ob hp).mul hx hp))
      ((o2.mul hx hp).mul hy hp)).add ((o2.mul hz hp).mul hw hp))
      (o24.mul (oa.mul ob hp) hp)
  have eq : a*b = 2*C := by
    unfold C a b
    linear_combination bad
  apply one_odd hp
  refine ⟨C*wave ψ (-(s+t)),oC.mul (power_order ψ _) hp,?_⟩
  have c : a*b*wave ψ (-(s+t)) = 1 := by
    unfold a b
    rw [← join hp,wave_cancel hp]
  rw [← c,eq,mul_assoc]

end RF.T41.Fourteen.Rows.Six
