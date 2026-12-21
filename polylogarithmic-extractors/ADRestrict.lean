module

-- Extract from Approximate Duality, abridged for this project. See PROVENANCE.md.

public import ADFourier
import ADBinary

/-! Restricting the spectrum to a coset and projecting the original law. -/

public section
noncomputable section

namespace ApproximateDuality

open Classical

variable {G D : Type} [AddCommGroup G] [AddCommGroup D] {e : G → D → ℂ}

/-- Pair a quotient of the original group directly with the given subgroup of characters. -/
@[expose] def perfect.restrict (he : perfect e) (V : AddSubgroup D) :
    (G ⧸ he.annLeft V) → V → ℂ :=
  Quotient.lift (s := QuotientAddGroup.leftRel _) (fun x y => e x y) (by
    intro x z hx
    funext y
    have h := he.mem_annLeft.mp (QuotientAddGroup.leftRel_apply.mp hx) y y.2
    calc
      e x y = e x y * e (-x + z) y := (mul_one _).symm.trans (by rw [h])
      _ = e z y := by rw [← he.add_left, add_neg_cancel_left])

/-- This smaller pairing is still perfect. -/
theorem perfect.restrict_perfect (he : perfect e) (V : AddSubgroup D) :
    perfect (he.restrict V) := by
  have hs := QuotientAddGroup.mk'_surjective (he.annLeft V)
  refine ⟨fun x y => ?_, fun x z y => ?_, fun x y w => ?_, fun x h => ?_, fun y h => ?_⟩
  · obtain ⟨x,rfl⟩ := hs x
    exact he.norm_eq _ _
  · obtain ⟨x,rfl⟩ := hs x
    obtain ⟨z,rfl⟩ := hs z
    rw [← map_add]
    exact he.add_left _ _ _
  · obtain ⟨x,rfl⟩ := hs x
    exact he.add_right _ _ _
  · obtain ⟨x,rfl⟩ := hs x
    change (x : G ⧸ he.annLeft V) = 0
    rw [QuotientAddGroup.eq_zero_iff]
    exact he.mem_annLeft.mpr (fun y hy => h ⟨y,hy⟩)
  · exact Subtype.ext (he.2.2.2.2 y (fun x => h (QuotientAddGroup.mk' (he.annLeft V) x)))

variable [Fintype G]

/-- A translation on the dual side can be absorbed into a bounded weight on the quotient. -/
theorem perfect.restrict_coeff (he : perfect e) (V : AddSubgroup D) (y : D)
    (p : Law G) (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ∃ g : G ⧸ he.annLeft V → ℂ, (∀ x, ‖g x‖ ≤ 1) ∧
      ∀ v : V, weightedCoeff (he.restrict V) (Law.map p (QuotientAddGroup.mk' (he.annLeft V)))
        g v = weightedCoeff e p f (y + v) := by
  let φ := QuotientAddGroup.mk' (he.annLeft V)
  let w := fun x => f x * e x y
  refine ⟨pushWeight p φ w, norm_pushWeight_le p φ w (fun x => ?_), fun v => ?_⟩
  · simpa only [w, norm_mul, he.norm_eq, mul_one] using hf x
  · unfold weightedCoeff
    change (∑ z, ((Law.map p φ).mass z : ℂ) * pushWeight p φ w z * he.restrict V z v) = _
    simp only [imageLaw_mul_pushWeight]
    rw [sum_image_mul φ (fun x => (p.mass x : ℂ) * w x) (fun z => he.restrict V z v)]
    change (∑ x, (p.mass x : ℂ) * w x * e x v) = _
    simp only [w, he.add_right, mul_assoc]

variable [Fintype D]

/-- For a bounded weight, Parseval gives an upper bound using unweighted collision entropy. -/
theorem perfect.weighted_parseval (he : perfect e) (p : Law G) (f : G → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) :
    ∑ y, ‖weightedCoeff e p f y‖ ^ 2 ≤
      (2 : ℝ) ^ (bits (Fintype.card G) - collision p ⊥) := by
  unfold weightedCoeff
  rw [he.sum_norm_sq (fun x => (p.mass x : ℂ) * f x), ← he.card_eq]
  simp only [collision, cosetMass_bot, sub_neg_eq_add, ← sq, Real.rpow_add two_pos,
    rpow_bits (by exact_mod_cast Fintype.card_pos : 0 < (Fintype.card G : ℝ)),
    rpow_bits (sum_sq_mass_pos p)]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (Nat.cast_nonneg _)
  rw [norm_mul, Complex.norm_of_nonneg (p.nonneg _)]
  exact pow_le_pow_left₀ (mul_nonneg (p.nonneg _) (norm_nonneg _))
    (mul_le_of_le_one_right (p.nonneg _) (hf x)) _

end ApproximateDuality
