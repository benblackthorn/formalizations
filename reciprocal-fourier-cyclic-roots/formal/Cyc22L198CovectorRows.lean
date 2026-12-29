module

public import Cyc22L198Rescale
public import Cyc22EraseAway

public section

namespace RF.CyclicRootRoles.At22.Overlap
open scoped BigOperators Classical
noncomputable section
open Cyc22.LengthInterface.Erasure.Moving (away)
variable {h : Weight} {i : G} {m n : Mark}
variable {T : Type} [CommRing T]

theorem in_closure : graphIdeal h i m ≤ graphClosure h i m := by
  intro u hu
  apply Ideal.subset_span
  exact ⟨0, by simpa only [pow_zero, one_mul] using hu⟩

theorem closure_test (u : Ambient) :
    u ∈ graphClosure h i m ↔ ∃ l : ℕ, (epsVar*gVar)^l*u ∈ graphIdeal h i m := by
  let π := Ideal.Quotient.mk (graphIdeal h i m)
  let I := Ideal.comap π (away (π (epsVar*gVar)))
  have test (v : Ambient) :
      v ∈ I ↔ ∃ l : ℕ, (epsVar*gVar)^l*v ∈ graphIdeal h i m := by
    change (∃ l : ℕ, (π (epsVar*gVar))^l * π v = 0) ↔ _
    apply exists_congr
    intro l
    rw [← map_pow, ← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem
  constructor
  · intro hu
    have inc : graphClosure h i m ≤ I := by
      apply Ideal.span_le.mpr
      exact fun v hv => (test v).mpr hv
    exact (test u).mp (inc hu)
  exact fun hu => Ideal.subset_span hu

theorem cancel_product (l : ℕ) (x : Ambient ⧸ graphClosure h i m)
    (hx : (Ideal.Quotient.mk (graphClosure h i m) (epsVar*gVar))^l * x = 0) :
    x = 0 := by
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective (I := graphClosure h i m) x
  rw [← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, closure_test] at hx
  obtain ⟨r, hr⟩ := hx
  rw [Ideal.Quotient.eq_zero_iff_mem, closure_test]
  exact ⟨r+l, by rwa [pow_add, mul_assoc]⟩

theorem scale_rows (f : Ambient →+* T) (d : T)
    (ok : graphIdeal h i m ≤ RingHom.ker f) (inv : d*f (reciprocal n) = 1) :
    graphIdeal h i n ≤ RingHom.ker (scale f d) := by
  apply Ideal.span_le.mpr
  intro u hu
  change scale f d u = 0
  rcases hu with rfl | rfl | ⟨j,rfl⟩ | ⟨a,rfl⟩
  · have hi : f (position i - 1) = 0 := ok (Ideal.subset_span (Or.inl rfl))
    simpa only [map_sub, map_one, scale_x] using hi
  · rw [map_sub, scale_c, map_one, inv, sub_self]
  · have hrow : f (movingForm j * reciprocal j - gVar * movingWeight h j) = 0 :=
      ok (Ideal.subset_span (Or.inr (Or.inr (Or.inl ⟨j,rfl⟩))))
    calc
      _ = d * f (movingForm j * reciprocal j - gVar * movingWeight h j) := by
        simp only [map_sub, map_mul, scale_form, scale_c, scale_g, scale_weight]
        rw [mul_sub, mul_left_comm (f (movingForm j)) d, mul_assoc d (f gVar)]
      _ = 0 := by rw [hrow, mul_zero]
  · have hcol :
        f (∑ j : Mark, MvPolynomial.C (coefficient j a) * reciprocal j) = 0 :=
      ok (Ideal.subset_span (Or.inr (Or.inr (Or.inr ⟨a,rfl⟩))))
    calc
      _ = d * f (∑ j : Mark, MvPolynomial.C (coefficient j a) * reciprocal j) := by
        rw [map_sum, map_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [map_mul, scale_C, scale_c, map_mul, mul_left_comm]
      _ = 0 := by rw [hcol, mul_zero]

theorem scale_product (f : Ambient →+* T) (d : T) :
    scale f d (epsVar*gVar) = d * f (epsVar*gVar) := by
  rw [map_mul, scale_eps, scale_g, map_mul, mul_left_comm]

theorem scale_contracted (f : Ambient →+* T) (d : T)
    (ok : graphClosure h i m ≤ RingHom.ker f)
    (reg : ∀ (k : ℕ) x, (f (epsVar*gVar))^k*x = 0 → x = 0)
    (inv : d*f (reciprocal n) = 1) :
    graphClosure h i n ≤ RingHom.ker (scale f d) := by
  apply Ideal.span_le.mpr
  rintro u ⟨k,hk⟩
  have eq : scale f d ((epsVar*gVar)^k*u) = 0 :=
    scale_rows f d (le_trans in_closure ok) inv hk
  rw [map_mul, map_pow, scale_product, mul_pow, mul_assoc] at eq
  have ud : IsUnit (d^k) := by
    apply unit_of_inverse (b := (f (reciprocal n))^k)
    rw [mul_comm, ← mul_pow, inv, one_pow]
  exact reg k _ (remove_unit ud eq)

end
end RF.CyclicRootRoles.At22.Overlap
