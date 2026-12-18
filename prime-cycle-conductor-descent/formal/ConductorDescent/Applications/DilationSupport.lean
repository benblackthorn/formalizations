module

public import ConductorDescent.Applications.SignedLabels
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Order.Interval.Finset.Nat
import ConductorDescent.Applications.DiagonalPacking

/-!
# Residues up to sign at a variable odd modulus

Each nonidentity inverse class has one representative in the
lower half of the exponent interval. Passing to these representatives
does not increase the number of occupied classes.
-/

public section

namespace ConductorDescent.Dilation

/-- Representatives of occupied nonidentity classes. -/
@[expose]
noncomputable def classes (q : ℕ) (ζ : ℂ) (S : Finset ℂ) : Finset ℕ :=
  (Finset.Icc 1 (q / 2)).filter fun i => orientedLabel (ζ ^ i) ∈ S.image orientedLabel

variable {q : ℕ} {ζ : ℂ} {S : Finset ℂ}

theorem class_bounds {i : ℕ} (hi : i ∈ classes q ζ S) : 0 < i ∧ 2 * i ≤ q := by
  have h := Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1
  omega

theorem class_one (hq : 2 ≤ q) (h : ζ ∈ S) : 1 ∈ classes q ζ S :=
  Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega),
    by rw [pow_one]; exact Finset.mem_image_of_mem _ h⟩

private theorem opposite (hζ : IsPrimitiveRoot ζ q) (hq : 0 < q) {i : ℕ} (hi : i ≤ q) :
    ζ ^ (q - i) = (ζ ^ i)⁻¹ := by
  rw [pow_sub₀ _ (hζ.ne_zero hq.ne') hi, hζ.pow_eq_one, one_mul]

theorem classes_le (hq : q % 2 = 1) (hζ : IsPrimitiveRoot ζ q) (S : Finset ℂ) :
    (classes q ζ S).card ≤ ((S.image orientedLabel).erase 1).card := by
  refine Finset.card_le_card_of_injOn (fun i => orientedLabel (ζ ^ i)) ?_ ?_
  · intro i hi
    have hb := class_bounds hi
    exact Finset.mem_erase.mpr ⟨oriented_ne (hζ.pow_ne_one_of_pos_of_lt hb.1.ne' (by omega)),
      (Finset.mem_filter.mp hi).2⟩
  intro i hi j hj he
  have hu := class_bounds hi
  have hv := class_bounds hj
  rcases oriented_equal he with h | h
  · exact hζ.pow_inj (by omega) (by omega) h
  rw [← opposite hζ (by omega) (by omega)] at h
  have := hζ.pow_inj (by omega) (by omega) h
  omega

theorem representative [NeZero q] (hζ : IsPrimitiveRoot ζ q)
    {x : ℂ} (hx : x ∈ S) (hw : x ^ q = 1) (hg : x ≠ 1) :
    ∃ i ∈ classes q ζ S, ζ ^ i = x ∨ ζ ^ i = x⁻¹ := by
  obtain ⟨i, hi, rfl⟩ := hζ.eq_pow_of_pow_eq_one hw
  have he : i ≠ 0 := fun h => hg (by rw [h, pow_zero])
  by_cases hs : i ≤ q / 2
  · exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega),
      Finset.mem_image_of_mem _ hx⟩, Or.inl rfl⟩
  have h := opposite hζ (by omega) hi.le
  exact ⟨q - i, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega), by
    rw [h, oriented_inv]
    exact Finset.mem_image_of_mem _ hx⟩, Or.inr h⟩

end ConductorDescent.Dilation
