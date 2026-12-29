module

public import Cyc22LiteralTwoColumnDivisorPivot
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Data.Set.Insert
public import Mathlib.LinearAlgebra.Span.Defs

public section

/-! Exact Cramer normalization of two already supplied integral columns. A nonzero divisor-min
minor makes both columns integral with original pivot entries (1,0) and (0,1). Their images span
exactly the two supplied columns; integral pivot values of a field vector recover integral
coordinates on the normalized columns. No existence of an actual C22 relation plane, no
two-orientation classifier, and no rank twenty case. -/

noncomputable section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

variable {A K ι : Type*} [CommRing A] [Field K]

/-- Literal pivot chart. The displayed factors live in the coefficient
ring, not in a localization obtained by dividing by the minor. -/
structure C22LiteralTwoPivotColumns (x y : ι → A) (i j : ι) where
  minor_ne_zero : c22LiteralTwoColumnMinor x y i j ≠ 0
  /-- Minor with the first pivot site replaced divided by the pivot minor. -/
  first : ι → A
  /-- Minor with the second pivot site replaced divided by the pivot minor. -/
  second : ι → A
  first_mul (l : ι) :
    c22LiteralTwoColumnMinor x y i j * first l = c22LiteralTwoColumnMinor x y l j
  second_mul (l : ι) :
    c22LiteralTwoColumnMinor x y i j * second l = c22LiteralTwoColumnMinor x y i l

/-- Input exactly the ordered divisor-min pivot already chosen on the
original labels. Nothing about the two column families is changed. -/
@[expose] noncomputable def c22LiteralTwoPivotColumnsOfDivides (x y : ι → A) (i j : ι)
    (hδ : c22LiteralTwoColumnMinor x y i j ≠ 0)
    (hDiv : ∀ l m : ι, c22LiteralTwoColumnMinor x y i j ∣ c22LiteralTwoColumnMinor x y l m) :
    C22LiteralTwoPivotColumns x y i j where
  minor_ne_zero := hδ
  first l := Classical.choose (dvd_def.mp (hDiv l j))
  second l := Classical.choose (dvd_def.mp (hDiv i l))
  first_mul l := (Classical.choose_spec (dvd_def.mp (hDiv l j))).symm
  second_mul l := (Classical.choose_spec (dvd_def.mp (hDiv i l))).symm

/-- Linear span of the two columns after applying the coefficient map. -/
abbrev c22LiteralMappedTwoColumnSpan (φ : A →+* K) (x y : ι → A) : Submodule K (ι → K) :=
  Submodule.span K ({φ ∘ x, φ ∘ y} : Set (ι → K))

namespace C22LiteralTwoPivotColumns

variable {x y : ι → A} {i j : ι}

theorem minor_map_ne_zero (F : C22LiteralTwoPivotColumns x y i j)
    (φ : A →+* K) (hφ : Function.Injective φ) :
    φ (c22LiteralTwoColumnMinor x y i j) ≠ 0 := by
  intro h
  apply F.minor_ne_zero
  apply hφ
  simpa only [map_zero] using h

theorem first_map (F : C22LiteralTwoPivotColumns x y i j)
    (φ : A →+* K) (hφ : Function.Injective φ) (l : ι) :
    φ (F.first l) = φ (c22LiteralTwoColumnMinor x y l j) /
      φ (c22LiteralTwoColumnMinor x y i j) := by
  apply (eq_div_iff_mul_eq (F.minor_map_ne_zero φ hφ)).2
  rw [mul_comm, ← map_mul, F.first_mul]

theorem second_map (F : C22LiteralTwoPivotColumns x y i j)
    (φ : A →+* K) (hφ : Function.Injective φ) (l : ι) :
    φ (F.second l) = φ (c22LiteralTwoColumnMinor x y i l) /
      φ (c22LiteralTwoColumnMinor x y i j) := by
  apply (eq_div_iff_mul_eq (F.minor_map_ne_zero φ hφ)).2
  rw [mul_comm, ← map_mul, F.second_mul]

theorem pivotValues (F : C22LiteralTwoPivotColumns x y i j)
    (φ : A →+* K) (hφ : Function.Injective φ) :
    F.first i = 1 ∧ F.first j = 0 ∧ F.second i = 0 ∧ F.second j = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply hφ
    rw [F.first_map φ hφ i, div_self (F.minor_map_ne_zero φ hφ), map_one]
  · apply hφ
    rw [F.first_map φ hφ j, map_zero]
    simp [c22LiteralTwoColumnMinor, mul_comm]
  · apply hφ
    rw [F.second_map φ hφ i, map_zero]
    simp [c22LiteralTwoColumnMinor, mul_comm]
  · apply hφ
    rw [F.second_map φ hφ j, div_self (F.minor_map_ne_zero φ hφ), map_one]

/-- Cramer's identity at every original row. The two scalar coordinates
of a field vector are exactly the two original pivot evaluations. -/
theorem reconstruct (F : C22LiteralTwoPivotColumns x y i j)
    (φ : A →+* K) (hφ : Function.Injective φ) {w : ι → K}
    (hw : w ∈ c22LiteralMappedTwoColumnSpan φ x y) (l : ι) :
    w l = w i * φ (F.first l) + w j * φ (F.second l) := by
  obtain ⟨a, b, hab⟩ := (Submodule.mem_span_pair (R := K)).mp
    (show w ∈ Submodule.span K ({φ ∘ x, φ ∘ y} : Set (ι → K)) from hw)
  have hEval (t : ι) : w t = a * φ (x t) + b * φ (y t) := by
    have ht := congrFun hab t
    change a * φ (x t) + b * φ (y t) = w t at ht
    exact ht.symm
  have hCross : w l * φ (c22LiteralTwoColumnMinor x y i j) =
      w i * φ (c22LiteralTwoColumnMinor x y l j) +
      w j * φ (c22LiteralTwoColumnMinor x y i l) := by
    rw [hEval l, hEval i, hEval j]
    simp only [c22LiteralTwoColumnMinor, map_mul, map_sub]
    ring
  calc
    w l = (w i * φ (c22LiteralTwoColumnMinor x y l j) +
        w j * φ (c22LiteralTwoColumnMinor x y i l)) /
        φ (c22LiteralTwoColumnMinor x y i j) :=
      (eq_div_iff_mul_eq (F.minor_map_ne_zero φ hφ)).2 hCross
    _ = _ := by
      rw [F.first_map φ hφ l, F.second_map φ hφ l]
      simp only [div_eq_mul_inv]
      ring

/-- No plane outside this specified two-column span is invoked. -/
theorem mapped_span_eq (F : C22LiteralTwoPivotColumns x y i j)
    (φ : A →+* K) (hφ : Function.Injective φ) :
    c22LiteralMappedTwoColumnSpan φ F.first F.second =
      c22LiteralMappedTwoColumnSpan φ x y := by
  apply le_antisymm
  · have hFirst : φ ∘ F.first ∈ c22LiteralMappedTwoColumnSpan φ x y := by
      apply (Submodule.mem_span_pair (R := K)).mpr
      refine ⟨φ (y j) / φ (c22LiteralTwoColumnMinor x y i j),
        -(φ (x j) / φ (c22LiteralTwoColumnMinor x y i j)), ?_⟩
      funext l
      change _ * φ (x l) + _ * φ (y l) = φ (F.first l)
      rw [F.first_map φ hφ l]
      simp only [c22LiteralTwoColumnMinor, map_sub, map_mul, div_eq_mul_inv]
      ring
    have hSecond : φ ∘ F.second ∈ c22LiteralMappedTwoColumnSpan φ x y := by
      apply (Submodule.mem_span_pair (R := K)).mpr
      refine ⟨-(φ (y i) / φ (c22LiteralTwoColumnMinor x y i j)),
        φ (x i) / φ (c22LiteralTwoColumnMinor x y i j), ?_⟩
      funext l
      change _ * φ (x l) + _ * φ (y l) = φ (F.second l)
      rw [F.second_map φ hφ l]
      simp only [c22LiteralTwoColumnMinor, map_sub, map_mul, div_eq_mul_inv]
      ring
    exact Submodule.span_le.mpr
      (Set.insert_subset_iff.mpr ⟨hFirst, Set.singleton_subset_iff.mpr hSecond⟩)
  · intro w hw
    apply (Submodule.mem_span_pair (R := K)).mpr
    refine ⟨w i, w j, ?_⟩
    funext l
    exact (F.reconstruct φ hφ hw l).symm

end C22LiteralTwoPivotColumns

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
