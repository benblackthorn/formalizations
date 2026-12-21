module

-- Extract from Approximate Duality, abridged for this project. See PROVENANCE.md.

public import ADRate
import ADPiece
import ADTilt
import ADProjection
import ADRestrict

/-! The coset estimate on the dual and relative contraction after spreading. -/

public section
noncomputable section

namespace ApproximateDuality

open Classical

/-- On any coset in the dual, the squared norm sum is bounded by the cost of
the corresponding projected law. The translated coefficient uses a bounded weight. -/
theorem perfect.coset_parseval {G D : Type} [Fintype G] [Fintype D]
    [AddCommGroup G] [AddCommGroup D] {e : G → D → ℂ} (he : perfect e) (p : Law G)
    (hp : isSpread p (9/10)) (V : AddSubgroup D) (y : D) :
    (∑ w, if w - y ∈ V then ‖weightedCoeff e p (fun _ => 1) w‖ ^ 2 else 0) ≤
      (2 : ℝ) ^ (logSize V / 10) := by
  let φ := QuotientAddGroup.mk' (he.annLeft V)
  have hs := QuotientAddGroup.mk'_surjective (he.annLeft V)
  have he' := he.restrict_perfect V
  obtain ⟨g,hg,hc⟩ := he.restrict_coeff V y p (fun _ => 1) (fun _ => by simp)
  have h := he'.weighted_parseval (imageLaw p φ) g hg
  rw [sum_coset (fun w => ‖weightedCoeff e p (fun _ => 1) w‖ ^ 2)]
  simp only [← hc]
  refine h.trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
  rw [collision_image, he'.card_eq]
  have h0 := hp ((⊥ : AddSubgroup (G ⧸ he.annLeft V)).comap φ)
  rw [← bits_index, AddSubgroup.index_comap_of_surjective _ hs, AddSubgroup.index_bot,
    Nat.card_eq_fintype_card, he'.card_eq] at h0
  rw [logSize, Nat.card_eq_fintype_card]
  linarith

/-- The tilted-law estimate reduces the deficit of a spread law by a factor of four. -/
theorem deficit_after_spread {C : ℝ} (h9 : nineAt C)
    (q : ℕ) (hq : 2 ≤ q) (G : Type) [Fintype G] [AddCommGroup G]
    (kill : ∀ x : G, q • x = 0) (p : Law G) (hp : isSpread p (9/10))
    (a : ℕ) (ha : 0 < a) (hev : Even a) (hlen : (q : ℝ) ^ C * 8 ≤ a) :
    bits (Fintype.card G) - -bits (∑ z, sumMass (fun _ : Fin (2*a+1) => p) z ^ 2) ≤
      (bits (Fintype.card G) - -bits (∑ z, p.mass z ^ 2)) / 4 := by
  obtain ⟨D, _, _, e, he⟩ := exists_perfect G
  rw [← he.log_parseval_power, ← he.log_parseval]
  exact tilt_deficit h9 hq kill he p ha hev hlen (he.coset_parseval p hp)

end ApproximateDuality
