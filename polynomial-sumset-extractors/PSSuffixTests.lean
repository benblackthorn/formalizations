module

public import PSRandom

/-! Mixed coordinate differences and the linear equations forced by equal restrictions. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

variable {n d : ℕ}

/-- The mixed derivative in the coordinates of `J`. When the other suffix bits are zero,
this is the coefficient of `J` in the restricted polynomial. -/
private def suffixDerivative (f : Coeff n (d + 1)) (J : Finset (Fin n)) (x : V n) : F :=
  ∑ t, if J ⊆ t.val then f t * mon x (t.val \ J) else 0

private theorem suffixDerivative_step (f : Coeff n (d + 1)) (J : Finset (Fin n))
    (x : V n) (i : Fin n) (b : F) :
    suffixDerivative f J (x + Pi.single i b) - suffixDerivative f J x =
      if i ∈ J then 0 else suffixDerivative f (insert i J) x * b := by
  have unchanged (A : Finset (Fin n)) (hi : i ∉ A) :
      mon (x + Pi.single i b) A = mon x A := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [Pi.add_apply, Pi.single_eq_of_ne (ne_of_mem_of_not_mem hj hi), add_zero]
  by_cases hi : i ∈ J
  · rw [ite_eq_left hi, sub_eq_zero]
    apply Finset.sum_congr rfl
    intro t _
    rw [unchanged _ (by simp [hi])]
  rw [ite_eq_right hi]
  unfold suffixDerivative
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t _
  simp only [Finset.insert_subset_iff, Finset.sdiff_insert]
  by_cases hJ : J ⊆ t.val
  · by_cases hit : i ∈ t.val
    · have hmem := Finset.mem_sdiff.mpr ⟨hit, hi⟩
      have factor (y : V n) : mon y (t.val \ J) = y i * mon y ((t.val \ J).erase i) :=
        (Finset.mul_prod_erase _ y hmem).symm
      rw [ite_eq_left hJ, ite_eq_left hJ, ite_eq_left ⟨hit, hJ⟩, ← mul_sub, factor, factor x,
        unchanged _ (Finset.notMem_erase _ _), ← sub_mul, Pi.add_apply, Pi.single_eq_same,
        add_sub_cancel_left, mul_comm b, mul_assoc]
    · rw [unchanged _ (by simp [hit])]
      simp [hit]
  · simp [hJ]

private theorem suffixDerivative_top (f : Coeff n (d + 1)) {J : Finset (Fin n)}
    (hJ : J.card = d + 1) (x : V n) :
    suffixDerivative f J x = suffixTopCoeff f J := by
  unfold suffixDerivative suffixTopCoeff
  rw [dite_eq_left hJ, Fintype.sum_eq_single (⟨J, hJ.le⟩ : Term n (d + 1))]
  · simp [mon]
  · intro t ht
    apply ite_eq_right
    intro hsub
    exact ht (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (t.property.trans hJ.ge)).symm)

/-- Equality throughout a cube persists after taking differences in its free coordinates. -/
private theorem suffixDerivative_invariant (f : Coeff n (d + 1)) {S J : Finset (Fin n)}
    {a z : V n} (h : ∀ y ∈ inputCube S a, eval f (y + z) = eval f y) (hJ : J ⊆ S) :
    ∀ y ∈ inputCube S a, suffixDerivative f J (y + z) = suffixDerivative f J y := by
  induction J using Finset.induction_on with
  | empty =>
    simpa [suffixDerivative, eval] using h
  | @insert i J hi ih =>
    obtain ⟨hiS, hJS⟩ := Finset.insert_subset_iff.mp hJ
    intro y hy
    have hy' : y + Pi.single i 1 ∈ inputCube S a := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => ?_⟩
      rw [Pi.add_apply, Pi.single_eq_of_ne (ne_of_mem_of_not_mem hiS hj).symm, add_zero]
      exact (Finset.mem_filter.mp hy).2 j hj
    have step (w : V n) :
        suffixDerivative f (insert i J) w =
          suffixDerivative f J (w + Pi.single i 1) - suffixDerivative f J w := by
      rw [suffixDerivative_step, ite_eq_right hi, mul_one]
    rw [step, step y, add_right_comm y z, ih hJS _ hy', ih hJS _ hy]

private theorem suffixDerivative_linear_step (f : Coeff n (d + 1)) {J : Finset (Fin n)}
    (hJ : J.card = d) (x : V n) (i : Fin n) (b : F) :
    suffixDerivative f J (x + Pi.single i b) - suffixDerivative f J x =
      suffixTopCoeff f (insert i J) * b := by
  rw [suffixDerivative_step]
  by_cases hi : i ∈ J
  · simp [hi, suffixTopCoeff, hJ]
  · have hdeg : (insert i J).card = d + 1 := by rw [Finset.card_insert_of_notMem hi, hJ]
    rw [ite_eq_right hi, suffixDerivative_top f hdeg]

private theorem suffixDependence_of_top (f : Coeff n (d + 1)) (t : ℕ)
    (ht : ∀ S : Finset (Fin n), S.card = t → ∀ i ∈ S,
      ∃ J ∈ (S.erase i).powersetCard d, suffixTopCoeff f (insert i J) ≠ 0) :
    SuffixDependence t (eval f) := by
  intro S hS a i hi
  obtain ⟨J, hJ, htop⟩ := ht S hS i hi
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hJ
  by_contra hn
  have fixed : ∀ y ∈ inputCube S a, eval f (y + Pi.single i 1) = eval f y :=
    fun y hy => by_contra fun h => hn ⟨y, hy, h⟩
  have ha : a ∈ inputCube S a := by simp [inputCube]
  have heq := suffixDerivative_invariant f fixed (hsub.trans (Finset.erase_subset i S)) a ha
  have step := suffixDerivative_linear_step f hcard a i 1
  rw [heq, sub_self, mul_one] at step
  exact htop step.symm

private theorem sum_coordinate_changes (u : V n → F) (A : Finset (Fin n)) (L x z : V n)
    (h : ∀ i ∈ A, ∀ (y : V n) (b : F), u (y + Pi.single i b) - u y = L i * b) :
    u (x + ∑ i ∈ A, Pi.single i (z i)) - u x = ∑ i ∈ A, L i * z i := by
  induction A using Finset.induction_on generalizing x with
  | empty => simp
  | @insert i A hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← add_assoc,
      ← sub_add_sub_cancel _ (u (x + Pi.single i (z i))) _,
      ih _ (fun j hj => h j (Finset.mem_insert_of_mem hj)), h i (Finset.mem_insert_self _ _),
      add_comm]

/-- The change of a degree-`d` coefficient under a prefix shift is linear in the shift. -/
private theorem suffixDerivative_linear (f : Coeff n (d + 1)) {S J : Finset (Fin n)}
    (hJ : J.card = d) (x : V n) {z : V n} (hz : ∀ i ∈ S, z i = 0) :
    suffixDerivative f J (x + z) - suffixDerivative f J x =
      ∑ i ∈ Sᶜ, suffixTopCoeff f (insert i J) * z i := by
  have hsum : (∑ i ∈ Sᶜ, Pi.single i (z i) : V n) = z := by
    funext i
    rw [Finset.sum_apply, Finset.sum_pi_single]
    by_cases hi : i ∈ S
    · rw [hz i hi, ite_self]
    · exact ite_eq_left (Finset.mem_compl.mpr hi)
  have h := sum_coordinate_changes (suffixDerivative f J) Sᶜ
    (fun i => suffixTopCoeff f (insert i J)) x z
    (fun i _ y b => suffixDerivative_linear_step f hJ y i b)
  rwa [hsum] at h

private theorem collision_subset_suffixKernel (f : Coeff n (d + 1)) (S : Finset (Fin n))
    (x : V n) : collisionShifts (eval f) S x ⊆ suffixKernel f S := by
  intro z hz
  obtain ⟨hzero, hfixed⟩ := (Finset.mem_filter.mp hz).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzero, ?_⟩
  intro J hJ
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hJ
  rw [← suffixDerivative_linear f hcard x hzero, sub_eq_zero]
  exact suffixDerivative_invariant f hfixed hsub x (by simp [inputCube])

private theorem suffixDerivative_polar_step (f : Coeff n (d + 1)) {S J : Finset (Fin n)}
    (hsub : J ⊆ S) (hcard : J.card + 1 = d) {z : V n} (hz : ∀ i ∈ S, z i = 0)
    (i : Fin n) (hi : i ∈ Sᶜ) (y : V n) (b : F) :
    (suffixDerivative f J (y + Pi.single i b + z) - suffixDerivative f J (y + Pi.single i b)) -
      (suffixDerivative f J (y + z) - suffixDerivative f J y) = suffixPolar f S J z i * b := by
  have hiS := Finset.mem_compl.mp hi
  have hiJ : i ∉ J := fun h => hiS (hsub h)
  have hdeg : (insert i J).card = d := by rw [Finset.card_insert_of_notMem hiJ, hcard]
  rw [add_right_comm y (Pi.single i b) z, sub_sub_sub_comm, suffixDerivative_step,
    suffixDerivative_step, ite_eq_right hiJ, ite_eq_right hiJ, ← sub_mul,
    suffixDerivative_linear f hdeg y hz]
  apply congrArg (· * b)
  have hzero : suffixTopCoeff f (insert i (insert i J)) = 0 := by
    simp [suffixTopCoeff, hdeg]
  rw [suffixPolar, ite_eq_right hiS, ← Finset.add_sum_erase Sᶜ _ hi, hzero, zero_mul, zero_add]
  exact Finset.sum_congr rfl fun k _ => by rw [Finset.insert_comm]

/-- Top monomials force dependence on the free coordinates. Equal residual functions
force the linear kernel conditions and a common affine equation for each polar row. -/
theorem suffix_coefficient_tests : SuffixCoefficientTests := by
  intro n d hd f
  refine ⟨suffixDependence_of_top f, fun S => ⟨collision_subset_suffixKernel f S, ?_⟩⟩
  intro z J hJ
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hJ
  have hdeg : J.card + 1 = d := by omega
  let change (y : V n) := suffixDerivative f J (y + z) - suffixDerivative f J y
  refine ⟨-change 0, fun x hx => ?_⟩
  obtain ⟨hz, hfixed⟩ := (Finset.mem_filter.mp hx).2
  let y : V n := ∑ i ∈ Sᶜ, Pi.single i (x i)
  have hy : y ∈ inputCube S x := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩
    unfold y
    rw [Finset.sum_apply, Finset.sum_pi_single, ite_eq_left (Finset.mem_compl.mpr hi)]
  have hyzero : change y = 0 := sub_eq_zero.mpr (suffixDerivative_invariant f hfixed hsub y hy)
  have h := sum_coordinate_changes change Sᶜ (suffixPolar f S J z) 0 x
    (suffixDerivative_polar_step f hsub hdeg hz)
  rw [zero_add, hyzero, zero_sub] at h
  symm
  refine h.trans (Finset.sum_subset (Finset.subset_univ _) ?_)
  intro i _ hi
  have hiS : i ∈ S := by simpa using hi
  simp [suffixPolar, hiS]

end PolynomialSums
