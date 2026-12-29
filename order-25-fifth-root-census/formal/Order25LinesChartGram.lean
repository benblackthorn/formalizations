module

public import Order25LinesEntries

/-! Verify row and column orthogonality for the exponent chart. -/

public section

namespace LegendrePairs.Order25.Lines

open scoped ComplexConjugate

theorem chart_rows (B : Chart) : Bands (A B) := by
  rintro ⟨s,z⟩ ⟨t,x⟩ hn
  rw [Fintype.sum_prod_type]
  by_cases h : s=t
  · subst t
    have hz : z ≠ x := fun e => hn (by rw [e])
    have he (k y : F) : A B (s,z) (k,y) - A B (s,x) (k,y) = (z-x)*k := by
      simp only [A]
      ring
    simp only [he]
    rw [Finset.sum_comm]
    simp [orth _ (sub_ne_zero.mpr hz)]
  · refine Finset.sum_eq_zero fun k _ => ?_
    have hp : B.π k s - B.π k t ≠ 0 :=
      sub_ne_zero.mpr (fun e => h ((B.π k).injective e))
    let c := (z-x)*k + B.D k s - B.D k t
    calc
      _ = tone c * ∑ y, tone ((B.π k s - B.π k t)*y) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← tone_add]
        apply congrArg tone
        simp only [A,c]
        ring
      _ = 0 := by rw [orth _ hp,mul_zero]

theorem chart_cols (B : Chart) : Bands (fun i j => A B j i) := by
  rintro ⟨k,y⟩ ⟨l,u⟩ hn
  rw [Fintype.sum_prod_type]
  by_cases h : k=l
  · subst l
    have hy : y ≠ u := fun e => hn (by rw [e])
    have he (s z : F) : A B (s,z) (k,y) - A B (s,z) (k,u) =
        (y-u)*B.π k s := by simp only [A]; ring
    have hp : (∑ s, tone ((y-u)*B.π k s)) = 0 :=
      (Equiv.sum_comp (B.π k) (fun v => tone ((y-u)*v))).trans
        (orth _ (sub_ne_zero.mpr hy))
    simp only [he]
    rw [Finset.sum_comm]
    simp [hp]
  · refine Finset.sum_eq_zero fun s _ => ?_
    let c := B.D k s + y*B.π k s - B.D l s - u*B.π l s
    calc
      _ = tone c * ∑ z, tone ((k-l)*z) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [← tone_add]
        apply congrArg tone
        simp only [A,c]
        ring
      _ = 0 := by rw [orth _ (sub_ne_zero.mpr h),mul_zero]

theorem read_gram {X : Expo} {H : Square} {R S : Equiv.Perm Axis}
    {a b : Axis → F} (hx : Bands X)
    (h : ∀ i j, H (R i) (S j) = tone (X i j + a i + b j)) : Gram H := by
  intro r t
  obtain ⟨i,rfl⟩ := R.surjective r
  obtain ⟨u,rfl⟩ := R.surjective t
  calc
    _ = ∑ j, H (R i) (S j) * conj (H (R u) (S j)) :=
      (Equiv.sum_comp S (fun j => H (R i) j * conj (H (R u) j))).symm
    _ = (∑ j, tone (X i j - X u j)) * tone (a i - a u) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [h i j,h u j,← tone_sub,← tone_add]
      exact congrArg tone (by ring)
    _ = _ := by
      by_cases hi : i=u
      · subst u
        simp [tone_zero]
      · rw [hx i u hi,ite_eq_right (fun e => hi (R.injective e)),zero_mul]

end LegendrePairs.Order25.Lines
