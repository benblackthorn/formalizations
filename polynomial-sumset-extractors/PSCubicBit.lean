module

public import PolynomialSums
import PSExtractionSign
import PSGridFlat
import PSRare

/-! The one-bit specialization of cubic extraction. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

private theorem rare_singleton {α : Type} [Fintype α] {P : (Fin 1 → α) → Prop} {t : ℕ}
    (h : Rare P t) : Rare (fun x : α => P (fun _ => x)) t := by
  let e := (Equiv.funUnique (Fin 1) α).symm
  change Rare (fun x => P (e x)) t
  unfold Rare
  rw [Nat.card_congr (e.subtypeEquivOfSubtype (p := P)), Fintype.card_congr e]
  exact h

private theorem robust_of_one_bit {n k b h : ℕ} {f : Coeff n 3}
    (hf : Extracts k b h (fun _ : Fin 1 => f)) : RobustSumTest k b (h + h) 0 f := by
  intro U W
  simp only [Pi.zero_apply, zero_add]
  have bias : WeightedSumTest k b (fun x y => U x ⬝ᵥ W y) f := by
    intro p q hp hq u v hu hv L
    have bound := (hf p q hp hq).1 1 one_ne_zero u v hu hv
      (fun x y => U x ⬝ᵥ W y) ⟨U, W, fun _ _ => rfl⟩ L
    simpa only [Fin.sum_univ_one, Pi.one_apply, one_smul] using bound.le
  exact ⟨bias, grid_agreement_of_bias bias⟩

/-- The single nonzero parity gives all ranks up to twice the entropy loss.
With zero correction, the same bound controls agreement with a bit of the second input. -/
theorem cubic_bit_of_rate
    (pad : ∀ {n D k b r s : ℕ} {g : V n → V n → F} {f : Coeff n D},
      r ≤ s → RobustSumTest k b s g f → RobustSumTest k b r g f) :
    CubicRate → CubicBitRate := by
  rintro ⟨C, hC, rate⟩
  refine ⟨C, hC, ?_⟩
  intro n k h hk hkn hsize b t
  have hb : 2 * 1 ≤ b := by
    apply (Nat.le_div_iff_mul_le (Nat.mul_pos hC (by omega))).mpr
    simpa only [Nat.mul_one, Nat.mul_assoc] using hsize
  have tail := (rate n k h 1 hk hkn hsize le_rfl hb).2
  refine rare_of_imp (rare_singleton tail) ?_ le_rfl
  intro f hfail hf
  have robust := robust_of_one_bit hf
  apply hfail
  refine ⟨fun r hr => pad hr robust, sumset_sign_bound_of_weighted_bias ?_⟩
  intro p q hp hq u v hu hv
  simpa only [Pi.zero_apply, zero_dotProduct, add_zero, LinearMap.zero_apply] using
    (robust 0 0).1 p q hp hq u v hu hv 0

end PolynomialSums
