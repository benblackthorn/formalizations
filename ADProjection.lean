module

public import ADRate

/-! # Projecting lists along a surjective homomorphism (Section 8)

Pushing every law of a list forward along a homomorphism `φ : G →+ D` commutes with taking
the law of the independent sum, and the quotient collision entropy of an image law modulo
`B` is that of the original law modulo the preimage `φ⁻¹(B)`. For surjective `φ` the preimage
has the same index, so the cost `costM` of the projected list at `B` is the cost of the
original list at `φ⁻¹(B)`, shifted by the difference `log |G| - log |D|` of the log orders. -/

public section
noncomputable section

namespace ApproximateDuality

open Classical

variable {G D : Type} [Fintype G] [Fintype D] [AddCommGroup G] [AddCommGroup D] {k : ℕ}

/-- The quotient collision entropy of an image law modulo `B` is the quotient collision
entropy of the original law modulo the preimage of `B`. -/
theorem collision_image (φ : G →+ D) (p : Law G) (B : AddSubgroup D) :
    collision (imageLaw p φ) B = collision p (B.comap φ) := by
  unfold collision
  congr 2
  calc ∑ y, (imageLaw p φ).mass y * cosetMass (imageLaw p φ) B y
      = ∑ x, p.mass x * cosetMass (imageLaw p φ) B (φ x) :=
        sum_image_mul (⇑φ) p.mass (fun y => cosetMass (imageLaw p φ) B y)
    _ = ∑ x, p.mass x * cosetMass p (B.comap φ) x := by simp only [cosetMass_image]

omit [AddCommGroup G] [AddCommGroup D] in
/-- Integrating against independent draws from the image laws is integrating against
independent draws from the original laws, composed with `φ` in each coordinate. -/
theorem sum_prod_imageLaw_mul (φ : G → D) (p : Fin k → Law G) (F : (Fin k → D) → ℝ) :
    ∑ ys : Fin k → D, (∏ i, (imageLaw (p i) φ).mass (ys i)) * F ys =
      ∑ xs : Fin k → G, (∏ i, (p i).mass (xs i)) * F (fun i => φ (xs i)) := by
  simp only [imageLaw_mass, Fintype.prod_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun xs _ => ?_
  rw [Finset.sum_eq_single (fun i => φ (xs i))]
  · simp
  · intro ys _ hys
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hys
    have h0 : (if φ (xs i) = ys i then (p i).mass (xs i) else 0) = 0 :=
      ite_eq_right (Ne.symm hi)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) h0, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Pointwise form of `sumLaw_image`: the sum of independent image draws has the law of the
image of the independent sum. -/
theorem sumMass_image (φ : G →+ D) (p : Fin k → Law G) (z : D) :
    sumMass (fun i => imageLaw (p i) φ) z = ∑ x, if φ x = z then sumMass p x else 0 := by
  calc sumMass (fun i => imageLaw (p i) φ) z
      = ∑ y, sumMass (fun i => imageLaw (p i) φ) y * (if y = z then 1 else 0) := by
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    _ = ∑ ys : Fin k → D, (∏ i, (imageLaw (p i) φ).mass (ys i)) *
          (if ∑ i, ys i = z then 1 else 0) :=
        sum_sumMass_mul _ (fun y => if y = z then 1 else 0)
    _ = ∑ xs : Fin k → G, (∏ i, (p i).mass (xs i)) * (if ∑ i, φ (xs i) = z then 1 else 0) :=
        sum_prod_imageLaw_mul (⇑φ) p (fun ys => if ∑ i, ys i = z then 1 else 0)
    _ = ∑ xs : Fin k → G, (∏ i, (p i).mass (xs i)) * (if φ (∑ i, xs i) = z then 1 else 0) := by
        simp only [map_sum]
    _ = ∑ x, sumMass p x * (if φ x = z then 1 else 0) :=
        (sum_sumMass_mul p (fun x => if φ x = z then 1 else 0)).symm
    _ = ∑ x, if φ x = z then sumMass p x else 0 := by simp only [mul_ite, mul_one, mul_zero]

/-- Projecting each law of a list commutes with taking the law of the independent sum. -/
theorem sumLaw_image (φ : G →+ D) (p : Fin k → Law G) :
    sumLaw (fun i => imageLaw (p i) φ) = imageLaw (sumLaw p) φ := by
  have hm : ∀ z, (sumLaw (fun i => imageLaw (p i) φ)).mass z =
      (imageLaw (sumLaw p) φ).mass z := fun z => by
    rw [sumLaw_mass, imageLaw_mass, sumMass_image, sumLaw_mass]
  generalize sumLaw (fun i => imageLaw (p i) φ) = L at hm
  generalize imageLaw (sumLaw p) φ = R at hm
  cases L
  cases R
  congr 1
  exact funext hm

/-- Projecting a list along a surjective homomorphism preserves the cost up to the shift
`log |G| - log |D|`: the cost at `B` is the cost of the original list at `φ⁻¹(B)`, minus the
difference of the log orders. -/
theorem costM_image (φ : G →+ D) (hφ : Function.Surjective φ) (p : Fin k → Law G)
    (s : ℝ) (B : AddSubgroup D) :
    costM (fun i => imageLaw (p i) φ) s B = costM p s (B.comap φ) -
      (bits (Fintype.card G) - bits (Fintype.card D)) := by
  have h1 := bits_index B
  have h2 := bits_index (B.comap φ)
  rw [B.index_comap_of_surjective hφ] at h2
  unfold costM
  simp only [collision_image]
  linarith

end ApproximateDuality
