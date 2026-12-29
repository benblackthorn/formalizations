module

public import BHFifthPublicSolution

public section
namespace BHExamples.Quintic

open Butson.Quintic Butson.Fifth.Public
open Equiv Filter
open scoped Topology ComplexConjugate

/-- Five steps with the same nonzero mark distinguish the short orbit. -/
theorem period_five : fixedCount ((step J 1)^[5]) = 305 := by
  rw [cyclic_profile.2.2.2.2]
  decide

/-- The empty power with one marked origin has no unmarked contribution. -/
theorem single_zero : R' J 0 (fun _ => (0,0)) = 0 := by
  rw [((power_moments.1 0).2.2 _).1]
  norm_num

/-- At height zero the joint average is independent of the marking. -/
theorem joint_zero : S' J 0 (fun _ => (0,0)) = 0 := by
  have size : Nat.card ↥(actions J) = 6635520 :=
    forty_modes.2.2.2.2.1.trans forty_modes.2.2.2.2.2
  rw [((power_moments.1 0).2.2 _).2]
  unfold jointMoment
  simp only [pow_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    ← Nat.card_eq_fintype_card, size]
  norm_num

/-- At a nonzero mark the height-one joint formula gives forty. -/
theorem joint_one : S' J 1 (fun _ => (2,4)) = 40 := by
  rw [((power_moments.1 1).2.2 _).2, ← (power_moments.1 1).2.1, power_moments.2.2.1]
  norm_num

/-- The normalized bin for the smallest displayed counts. -/
theorem identity_bin : frequency 77 69 = 400 := distribution.2.1

/-- The number of normalized profiles of order ten. -/
theorem size_ten : Nat.card {π : Subtype normalized // order π.val = 10} = 25 :=
  order_cases.2.1

/-- The transposition of zero and one is outside the affine class. -/
theorem non_affine : nonaffine (swap 0 1) := by
  apply (double_orbit.2 _).mpr
  exact ⟨1,0,1,0,by decide,by decide,by simp⟩

/-- The coefficient of a nonzero argument in the inverse block. -/
theorem inverse_two : inverseSeed 1 2 = (2 : ZMod 5)⁻¹ := inversion_change.1 2

/-- A Fourier factor of order one leaves the original ranks. -/
theorem first_product : productRanks J 0 = (113,89) :=
  (fourier_partner.2 _ (Or.inl rfl)).1 0

/-- The inverse profile with one nontrivial Fourier factor. -/
theorem inverse_product : productRanks inverseSeed 1 = (2425,1825) :=
  (fourier_partner.2 _ (Or.inr rfl)).1 1

/-- Normalization and preservation of both original counts on the same input. -/
theorem first_normalization :
    ∃ π : Profile, normalized π ∧ equivalent J π ∧ R π 1 = 113 ∧ S π 1 = 89 := by
  obtain ⟨ν,_,_,_,_,_,h,_,e,k⟩ := normalization J
  exact ⟨ν.val,ν.property,h,e.trans power_moments.2.1,k.trans power_moments.2.2.1⟩

private theorem self (π : Profile) : equivalent π π := by
  exact ⟨Equiv.refl _,Equiv.refl _,fun _ => 1,fun _ => 1,
    fun _ => by simp,fun _ => by simp,fun _ _ => by simp⟩

/-- The unnormalized transposition realizes the second physical class. -/
theorem physical_ten : order J = 10 := (physical_classes J).2.mpr (self J)

/-- The identity profile is in the class covered by the upper bound. -/
theorem identity_limit : ∃ x : ℝ, Tendsto (printedGap (fun _ => Equiv.refl F)) atTop (𝓝 x) ∧
    0 ≤ x ∧ x ≤ 1/40 := by
  let π : Profile := fun _ => Equiv.refl F
  have h : order π = 5 := (physical_classes π).1.mpr (self π)
  exact remaining_density.2.2 π (by rw [h]; decide)

/-- A marked address with two nonzero coordinates and an entire nonzero step. -/
theorem marked_action :
    address (true,0,⟨3,by decide⟩) = (2,1,1,4) ∧
    ∃ σ : Perm Probe, step J 1 ∘ address = address ∘ σ := by
  obtain ⟨σ,h⟩ := forty_modes.2.2.1 _ ⟨[1],rfl⟩
  exact ⟨by decide, σ, funext h⟩

end BHExamples.Quintic
