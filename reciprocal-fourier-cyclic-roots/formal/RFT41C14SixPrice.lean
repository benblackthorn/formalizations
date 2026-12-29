module

public import RFT41C14SixAtom

public section

/- The one-frequency reverse step uses integer coefficients and zero augmentation, not a
field-valued evaluation table. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Six
open RF.T41.Fourteen.Newton RF.T41.Fourteen.Rows.Four

variable {ψ : ℂ} {P M Y : Finset I} {h i j n : I}

/-- Number of elements of the subset mapped to the stated residue. -/
@[expose] def ticket (P : Finset I) (u : I → I) (z : I) : ℤ :=
  ∑ x ∈ P, if u x = z then 1 else 0

theorem ticket_mass (P : Finset I) (u : I → I) :
    (∑ z, ticket P u z) = (P.card : ℤ) := by
  unfold ticket
  rw [Finset.sum_comm]
  simp

theorem ticket_wave (ψ : ℂ) (P : Finset I) (u : I → I) :
    spec ψ (ticket P u) 1 = ∑ x ∈ P, wave ψ (u x) := by
  simp only [spec,ticket,mul_one,Int.cast_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (u x)]
  · simp
  · intro z _ ne
    rw [ite_eq_right ne.symm,Int.cast_zero,zero_mul]
  · simp

theorem ticket_inj (P : Finset I) {u : I → I} (inj : Function.Injective u)
    (z : I) : ticket P u z = if z ∈ P.image u then 1 else 0 := by
  unfold ticket
  by_cases hz : z ∈ P.image u
  · rw [ite_eq_left hz]
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    rw [Finset.sum_eq_single x]
    · exact ite_eq_left rfl
    · intro y _ ne
      exact ite_eq_right (fun e => ne (inj e))
    · exact fun no => (no hx).elim
  · rw [ite_eq_right hz]
    apply Finset.sum_eq_zero
    intro x hx
    exact ite_eq_right (fun e => hz (Finset.mem_image.mpr ⟨x,hx,e⟩))

/-- Difference between the multiplicities of two exponent maps at one residue. -/
@[expose] def diff (P : Finset I) (h i j n z : I) : ℤ :=
  ticket P (exponentAt h i n) z - ticket P (exponentAt h j n) z

theorem diff_mass (P : Finset I) (h i j n : I) :
    (∑ z, diff P h i j n z) = 0 := by
  simp only [diff,Finset.sum_sub_distrib,ticket_mass,sub_self]

theorem spec_subtract (ψ : ℂ) (u v : I → ℤ) :
    spec ψ (fun z => u z - v z) 1 = spec ψ u 1 - spec ψ v 1 := by
  simp only [spec,Int.cast_sub,sub_mul,Finset.sum_sub_distrib]

theorem spec_double (ψ : ℂ) (u : I → ℤ) :
    spec ψ (fun z => u z + u z) 1 = spec ψ u 1 + spec ψ u 1 := by
  simp only [spec,Int.cast_add,add_mul,Finset.sum_add_distrib]

theorem diff_wave (hp : IsPrimitiveRoot ψ 7) (P : Finset I) (h i j n : I) :
    spec ψ (diff P h i j n) 1 = rowSum ψ P (atom ψ h i j) n := by
  rw [atom_sum hp]
  change spec ψ (fun z =>
    ticket P (exponentAt h i n) z - ticket P (exponentAt h j n) z) 1 = _
  rw [spec_subtract,ticket_wave,ticket_wave]; rfl

/-- If the original short equation holds, its doubled coefficients are
    exact integers at every exponent. No residue characteristic is used. -/
theorem short_price (hp : IsPrimitiveRoot ψ 7)
    (test : rowSum ψ P (atom ψ h i j) n = 2 * rowSum ψ Y (atom ψ h i j) n)
    (z : I) : diff P h i j n z = 2 * diff Y h i j n z := by
  let d := fun t => diff P h i j n t - (diff Y h i j n t + diff Y h i j n t)
  have ev : spec ψ d 1 = 0 := by
    unfold d
    rw [spec_subtract,spec_double,diff_wave hp,diff_wave hp,test,two_mul,sub_self]
  have aug : (∑ t, d t) = 0 := by
    unfold d
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,diff_mass,diff_mass]
    simp
  rw [two_mul]
  exact sub_eq_zero.mp (spec_one_aug_zero ψ hp d ev aug z)

end RF.T41.Fourteen.Rows.Six
