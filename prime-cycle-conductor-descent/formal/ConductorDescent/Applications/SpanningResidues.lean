module

public import ConductorDescent.Applications.SignedResidues
public import ConductorDescent.Applications.LabelBound
import ConductorDescent.Applications.AngleSets
import ConductorDescent.Applications.MarkedIncidences
import ConductorDescent.Applications.DiagonalPacking
import ConductorDescent.Applications.FiveAngles

/-!
# Applying the fifth-label test

At length 29 the five-label case saturates the position bound.
Each nonidentity class is therefore represented by a ratio with
both endpoints nonidentity, as required by the arithmetic test.
-/

public section

namespace ConductorDescent.AngleTests

variable {ζ : ℂ} {S : Finset ℂ}

private theorem from_ratio (hζ : IsPrimitiveRoot ζ 125)
    (hS : ∀ x ∈ S, x ^ 125 = 1) {x y : ℂ}
    (hx : x ∈ S) (hy : y ∈ S) (gx : x ≠ 1) (gy : y ≠ 1) {i : ℕ} (he : x / y = ζ ^ i) :
    ∃ a < 125, radius a ∈ support ζ S ∧ radius (i + a) ∈ support ζ S := by
  obtain ⟨a, ha, rfl⟩ := hζ.eq_pow_of_pow_eq_one (hS y hy)
  have hr : ζ ^ (i + a) = x := by
    rw [pow_add]
    exact ((div_eq_iff (pow_ne_zero a (hζ.ne_zero (by decide)))).mp he).symm
  exact ⟨a, ha, radius_mem hζ hy gy, radius_mem hζ (by rw [hr]; exact hx)
    (by rw [hr]; exact gx)⟩

theorem at_twenty_nine {A B : CyclicTime 29 → ℂ} (hp : SplitPair 6 A B)
    (hS : ∀ x ∈ labels A ∪ labels B, x ^ 125 = 1) (hζ : IsPrimitiveRoot ζ 125)
    (hm : ζ ∈ labels A ∪ labels B) : Fits (support ζ (labels A ∪ labels B)) := by
  let U := support ζ (labels A ∪ labels B)
  have hd := support_le hζ (labels A ∪ labels B)
  have hb : (((labels A ∪ labels B).image orientedLabel).erase 1).card ≤ 5 :=
    hp.label_bound (by decide)
  by_cases hu : U.card ≤ 4
  · exact four_labels (one_mem hm) (fun _ => mem_bounds) hu
  have hc : U.card = 5 := by change U.card ≤ _ at hd; omega
  have ht : (((labels A ∪ labels B).image orientedLabel).erase 1).card = 5 := by
    change U.card ≤ _ at hd
    omega
  refine five_labels (one_mem hm) (fun _ => mem_bounds) hc ?_
  intro i hi
  obtain ⟨z, hz, he⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hi).2
  have hg : z ≠ 1 := by
    have h := mem_bounds hi
    exact fun e => oriented_ne (hζ.pow_ne_one_of_pos_of_lt h.1.ne' (by omega))
      (he.symm.trans (by rw [e, oriented_one]))
  obtain ⟨x, hx, y, hy, gx, gy, hr⟩ := internal_relation hp ht hz
    (inverse_ne_of_power (n := 3) (hS z hz) hg)
  rcases oriented_equal he with h | h
  · exact from_ratio hζ hS hx hy gx gy (hr.trans h)
  exact from_ratio hζ hS hy hx gy gx (by rw [← inv_div, hr, h, inv_inv])

end ConductorDescent.AngleTests
