module

public import ConductorDescent.Applications.BlockBins
public import ConductorDescent.Applications.SharpMap
import ConductorDescent.Boundary.Roots

/-!
# Reading a block bin from digits modulo twenty-five

In a chosen generator of the label group, filter ordered pairs
from the digit support before applying the map back to phases.
-/

public section

namespace ConductorDescent

namespace SharpData

variable {A : CyclicTime 29 → ℂ} {ζ : ℂ} {L : ℕ} {S : Finset (Fin 25)}

theorem digit_bin (hζ : IsPrimitiveRoot ζ 25)
    (ha : rowLabels L A = S.image (phase ζ)) (d : Fin 25) :
    blockBin A L (phase ζ d) = ((S ×ˢ S).filter fun p => p.1 - p.2 = d).image
      (fun p => (phase ζ p.1, phase ζ p.2)) := by
  have he (i j : Fin 25) : phase ζ i * star (phase ζ j) = phase ζ d ↔ i - j = d := by
    have hj : phase ζ j ^ 25 = 1 := Boundary.letter_pow hζ.pow_eq_one
    rw [Boundary.star_eq_inv (by decide : (25 : ℕ) ≠ 0) hj,
      ← phase_neg hζ, ← phase_add hζ, ← sub_eq_add_neg, (phase_injective hζ).eq_iff]
  have hv (z : ℂ) : (∃ x, A x ^ L = z) ↔ z ∈ S.image (phase ζ) := by
    rw [← ha]
    simp only [rowLabels, Finset.mem_image, Finset.mem_univ, true_and]
  ext p
  simp only [mem_blockBin, hv, Finset.mem_filter, Finset.mem_product, Finset.mem_image]
  constructor
  · rintro ⟨⟨⟨i, hi, h₁⟩, ⟨j, hj, h₂⟩⟩, hd⟩
    rw [← h₁, ← h₂, he] at hd
    exact ⟨(i, j), ⟨⟨hi, hj⟩, hd⟩, Prod.ext h₁ h₂⟩
  rintro ⟨⟨i, j⟩, ⟨⟨hi, hj⟩, hd⟩, rfl⟩
  exact ⟨⟨⟨i, hi, rfl⟩, ⟨j, hj, rfl⟩⟩, (he i j).mpr hd⟩

theorem missing_digit (hζ : IsPrimitiveRoot ζ 25)
    (ha : rowLabels L A = S.image (phase ζ)) {d : Fin 25} (hd : d ∉ S)
    (x : CyclicTime 29) : A x ^ L ≠ phase ζ d := by
  intro he
  have hm : phase ζ d ∈ rowLabels L A := Finset.mem_image.mpr ⟨x, Finset.mem_univ _, he⟩
  rw [ha, Finset.mem_image] at hm
  obtain ⟨i, hi, he⟩ := hm
  exact hd ((phase_injective hζ he) ▸ hi)

end SharpData

end ConductorDescent
