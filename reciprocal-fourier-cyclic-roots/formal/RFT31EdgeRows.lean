module

public import RFT31EdgePresentation

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.BoundaryFibre

open MvPolynomial

variable {I K : Type} [Fintype I] [Fintype K]
  {A B : K → I → ℂ} {w : K → ℂ} {x u : I → ℂ}
  {o : I}

omit [Fintype K] in
/-- The defining chart, inverse and original Fourier product equations
are read as such even on nonreduced test algebras. -/
theorem rows_iff {R : Type} [CommRing R] [Algebra ℂ R] (p : I ⊕ I → R) :
    p ∈ Rect.points (equations A B w o) R ↔
      p (.inl o) = 1 ∧ (∀ i, p (.inl i) * p (.inr i) = 1) ∧
      ∀ k : K, (∑ i : I, algebraMap ℂ R (A k i) * p (.inl i)) *
        (∑ i : I, algebraMap ℂ R (B k i) * p (.inr i)) = algebraMap ℂ R (w k) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · simpa only [equations, map_sub, aeval_X, map_one, sub_eq_zero] using h none
    · intro i
      simpa only [equations, map_sub, map_mul, aeval_X, map_one, sub_eq_zero] using
        h (some (.inl i))
    · intro k
      simpa only [equations, map_sub, map_mul, map_sum, aeval_X, aeval_C, sub_eq_zero] using
        h (some (.inr k))
  · rintro ⟨h0, hi, hk⟩ j
    cases j with
    | none => simpa only [equations, map_sub, aeval_X, map_one, sub_eq_zero] using h0
    | some z =>
      cases z with
      | inl i =>
        simpa only [equations, map_sub, map_mul, aeval_X, map_one, sub_eq_zero] using hi i
      | inr k =>
        simpa only [equations, map_sub, map_mul, map_sum, aeval_X, aeval_C, sub_eq_zero] using
          hk k

/-- A coordinate vector and its pointwise reciprocal on disjoint slots. -/
noncomputable abbrev paired (x : I → ℂ) : I ⊕ I → ℂ := Sum.elim x (inverse x)

omit [Fintype K] in
theorem paired_mem (h : x ∈ fibre A B w o) : paired x ∈ Rect.points (equations A B w o) ℂ := by
  rw [rows_iff]
  refine ⟨h.1, fun i => mul_inv_cancel₀ (h.2.1 i), ?_⟩
  intro k
  simp only [Algebra.algebraMap_self_apply]
  exact h.2.2 k

omit [Fintype K] in
theorem recover {p : I ⊕ I → ℂ} (h : p ∈ Rect.points (equations A B w o) ℂ) :
    (fun i => p (.inl i)) ∈ fibre A B w o ∧ paired (fun i => p (.inl i)) = p := by
  obtain ⟨h0, hi, hk⟩ := (rows_iff p).mp h
  have hn (i : I) : p (.inl i) ≠ 0 := by
    intro he
    have hh := hi i
    rw [he, zero_mul] at hh
    exact zero_ne_one hh
  have hr (i : I) : (p (.inl i))⁻¹ = p (.inr i) := by
    calc
      _ = (p (.inl i))⁻¹ * (p (.inl i) * p (.inr i)) := by rw [hi, mul_one]
      _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ (hn i), one_mul]
  refine ⟨⟨h0, hn, ?_⟩, ?_⟩
  · intro k
    simpa only [profile, read, inverse, hr, Algebra.algebraMap_self_apply] using hk k
  · funext i
    cases i with
    | inl => rfl
    | inr j => exact hr j

end Legendre.Kary.Signed.Laurent.FourierNewton.BoundaryFibre
