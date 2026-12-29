module

public import RFT31TurnCollapse

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Ternary

open CongruenceTorus CongruenceTorus.Indexed

variable {n : ℕ} [NeZero n] {K : Subfield ℂ} {ω : ℂ} {B : ZMod n → ℂ}

open scoped Classical

variable {p : ℕ} [NeZero p] {R : Type*} [CommRing R] [IsDomain R]

/-- Set of distinct values taken by the integral word. -/
noncomputable abbrev colors (D : Model K ω B) :=
  (Finset.univ : Finset (ZMod n)).image D.vals

/-- Positions in a residue class with the given colour. -/
noncomputable abbrev marks (D : Model K ω B) (s : ZMod p) (c : integers K) :=
  (lane n s).filter (fun j => D.vals j = c)

/-- Count of a colour in a residue class. -/
noncomputable abbrev tally (D : Model K ω B) (s : ZMod p) (c : integers K) :=
  (marks D s c).card

theorem on_palette (D : Model K ω B) (hb : fixedOrder B 3) {c : integers K}
    (hc : c ∈ colors D) : c^3 = 1 := by
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hc
  exact D.cubic hb j

omit [NeZero p] in
theorem column_palette (D : Model K ω B) (s : ZMod p) :
    column D.vals s = ∑ c ∈ colors D, (tally D s c : integers K) * c := by
  have h (i : ZMod n) (_ : i ∈ lane n s) : D.vals i ∈ colors D :=
    Finset.mem_image_of_mem D.vals (Finset.mem_univ i)
  have h' := Finset.sum_fiberwise_of_maps_to' h (fun c => c)
  simpa only [Finset.sum_const,nsmul_eq_mul] using h'.symm

theorem indicator {a b : R} (ha : a^3 = 1) (hb : b^3 = 1) :
    (if a = b then (3 : R) else 0) = 1 + b^2*a + b*a^2 := by
  by_cases h : a = b
  · subst b
    rw [ite_eq_left rfl]
    linear_combination -2 * ha
  rw [ite_eq_right h]
  have hu : a^2+a*b+b^2 = 0 := by
    apply (mul_eq_zero.mp (show (a-b)*(a^2+a*b+b^2) = 0 by
      linear_combination ha - hb)).resolve_left (sub_ne_zero.mpr h)
  linear_combination hb - b * hu

omit [NeZero p] in
theorem moment_read (D : Model K ω B) (hb : fixedOrder B 3)
    (s : ZMod p) (c : integers K) (hc : c^3 = 1) :
    (tally D s c : integers K) * 3 =
      ((lane n s).card : integers K) + c^2 * column D.vals s +
        c * column (fun j => D.vals j ^ 2) s := by
  calc
    _ = ∑ j ∈ lane n s, if D.vals j = c then (3 : integers K) else 0 := by
      rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    _ = ∑ j ∈ lane n s, (1 + c^2 * D.vals j + c * D.vals j^2) := by
      refine Finset.sum_congr rfl ?_
      intro j _
      have h := indicator (D.cubic hb j) hc
      by_cases he : D.vals j = c
      · rw [ite_eq_left he] at h ⊢
        exact h
      · rw [ite_eq_right he] at h ⊢
        exact h
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        mul_one, column, Finset.mul_sum]

end Legendre.Kary.Signed.Laurent.FourierNewton.Ternary
