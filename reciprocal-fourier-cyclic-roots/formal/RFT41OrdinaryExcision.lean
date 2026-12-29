module

public import RFT41OrdinaryPullback

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary

open Module CategoryTheory CategoryTheory.Limits HomologicalComplex Preadditive Filter
open scoped Classical

universe u

variable {A : Type u} [TopologicalSpace A] (s t : Set A)

theorem radius_lt (n : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, radiusQ k n < ε := by
  obtain ⟨k, hk⟩ := exists_nat_gt ((n : ℝ) / ε)
  refine (eventually_ge_atTop k).mono ?_
  intro j hj
  have hj' : (k : ℝ) ≤ j := Nat.cast_le.mpr hj
  have h : (n : ℝ) / ε < (j : ℝ) + 1 :=
    (hk.trans_le hj').trans (lt_add_of_pos_right _ zero_lt_one)
  rw [radiusQ, widthQ, ← mul_div_assoc, mul_one, div_lt_iff₀ (by positivity), mul_comm ε]
  exact (div_lt_iff₀ he).mp h

theorem covered_template (hs : OpenInside s t s) (ht : OpenInside s t t) :
    EventuallyCovered s t tileQ := by
  intro n x
  obtain ⟨ε, he, hgap⟩ := gap_map s t hs ht n x
  refine (radius_lt n he).mono ?_
  intro k hk
  exact small_mesh s t n n x (radius_ge k n) hk hgap _ (tiled_mesh k n)

/-- Ordinary rational singular chains, for any two subsets open in
their union. Neither a closed cover nor a cover of an ambient superset. -/
theorem singular_open_pair (hs : OpenInside s t s) (ht : OpenInside s t t) :
    _root_.QuasiIso (comparison s t) :=
  quasi_of_eventual s t tileQ (covered_template s t hs ht)

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary
