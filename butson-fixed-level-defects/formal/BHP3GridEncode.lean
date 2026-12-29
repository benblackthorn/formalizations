module

public import BHP3GridCross

public section

/- Ordered pairs of like scalar lines carry one coefficient. Ordered
pairs of like triples carry I,A,A², where A is the unscaled first
matrix at the target (equal to that at the source). -/
namespace BHP3Rect.Paired
open Spectrum BHP3Minor.Lift

/-- Coefficients for the entries and polynomial blocks of the single commutant. -/
abbrev Budget := Marks → ℂ

/-- Unscaled triple matrix at the untwisted phase of the given frequency. -/
@[expose] noncomputable def seedMat (χ : Phase ℂ) (i : Wave) : Raw ℂ :=
  triple (kind i.2) (turnValue χ 1 i.1)

/-- The selected polynomial coefficient of a three-dimensional block. -/
@[expose] noncomputable def part (x : Budget) (p : Thick) (k : Fin 3) : ℂ :=
  x (.inr (p,k))

/-- Scalar entries on matching labels, extended by zero between distinct labels. -/
@[expose] noncomputable def fillS (x : Budget) : StripeArray := fun i j =>
  if h : stripe i = stripe j then x (.inl ⟨(i,j),h⟩) else 0

/-- Evaluate a quadratic polynomial in the selected triple matrix. -/
@[expose] noncomputable def boxAt (χ : Phase ℂ) (x : Budget) (p : Thick) : Raw ℂ :=
  Wheel.form (seedMat χ p.val.1) (part x p 0) (part x p 1) (part x p 2)

/-- Fill matching triple blocks with their polynomials and the other blocks with zero. -/
@[expose] noncomputable def fillT (χ : Phase ℂ) (x : Budget) : LaneArray := fun i j =>
  if h : lane i = lane j then boxAt χ x ⟨(i,j),h⟩ else 0

theorem getS (x : Budget) (p : Thin) : fillS x p.val.1 p.val.2 = x (.inl p) := by
  rw [fillS,dite_eq_left p.property]

theorem getT (χ : Phase ℂ) (x : Budget) (p : Thick) :
    fillT χ x p.val.1 p.val.2 = boxAt χ x p := by
  rw [fillT,dite_eq_left p.property]

theorem fillS_add (x y : Budget) (i j : Solo) :
    fillS (x+y) i j = fillS x i j + fillS y i j := by
  by_cases h : stripe i = stripe j <;> simp [fillS,h]

theorem fillS_scale (x : Budget) (c : ℂ) (i j : Solo) :
    fillS (c • x) i j = c * fillS x i j := by
  by_cases h : stripe i = stripe j <;> simp [fillS,h]

theorem fillT_add (χ : Phase ℂ) (x y : Budget) (i j : Wave) :
    fillT χ (x+y) i j = fillT χ x i j + fillT χ y i j := by
  by_cases h : lane i = lane j
  · simp only [fillT, dite_eq_left h, boxAt, Wheel.form, part, Pi.add_apply, add_smul]
    ac_rfl
  · simp [fillT,h]

theorem fillT_scale (χ : Phase ℂ) (x : Budget) (c : ℂ) (i j : Wave) :
    fillT χ (c • x) i j = c • fillT χ x i j := by
  by_cases h : lane i = lane j
  · simp only [fillT, dite_eq_left h, boxAt, Wheel.form, part, Pi.smul_apply, smul_eq_mul,
      smul_add, smul_smul]
  · simp [fillT,h]

end BHP3Rect.Paired
