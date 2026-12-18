module

public import ConductorDescent.Applications.CensusInvariant
public import ConductorDescent.Applications.CensusVariants
import ConductorDescent.Applications.CensusTime
public import ConductorDescent.Applications.PowerStability

/-!
# Digit moves give actual class paths

Every word in a chain passes the literal histograms. Evaluating at
the same primitive root gives a chain of the allowed moves inside
the normalized set at each positive power of five.
-/

public section

namespace ConductorDescent.Census

variable {ζ : ℂ} {a : ℕ} {P Q : Words}

/-- Evaluate a checked pair inside the stated normalized set. -/
@[expose]
noncomputable def point (hζ : IsPrimitiveRoot ζ 5) (ha : 1 ≤ a) {P : Words}
    (hv : Valid P) : Normal a :=
  ⟨evaluate ζ P, normalized_subset_of_dvd (dvd_pow_self 5 (by omega)) (hv.normalized hζ)⟩

private theorem scale_move (hζ : IsPrimitiveRoot ζ 5) (a : ℕ) (Q : Words)
    {k : ZMod 5} (hk : k ≠ 0) :
    CyclicMove (5 ^ a) (evaluate ζ Q) (evaluate ζ (scale k Q)) := by
  have hu : ¬ 5 ∣ k.val := by
    rw [← ZMod.natCast_eq_zero_iff, ZMod.natCast_zmod_val]
    exact hk
  have hm := (Nat.prime_five.coprime_iff_not_dvd.mpr hu).symm.pow_right a
  refine Or.inr (Or.inr (Or.inl ⟨k.val, hm, ?_⟩))
  have he (d : ZMod 5) : ζ ^ (k * d).val = (ζ ^ d.val) ^ k.val := by
    simpa only [ZMod.natCast_zmod_val] using scaled_letter hζ k.val d
  exact Prod.ext (funext fun x => he (Q.1 x.toAdd)) (funext fun x => he (Q.2 x.toAdd))

private theorem adjoint_value (hζ : IsPrimitiveRoot ζ 5) (w : Word) :
    powerRow ζ (digits (adjoint w)) = fun x => star (powerRow ζ (digits w) x⁻¹) :=
  funext fun x => neg_letter hζ (w (-x.toAdd))

theorem Reaches.related (h : Reaches P Q) (hζ : IsPrimitiveRoot ζ 5)
    (ha : 1 ≤ a) (hv : Valid P) :
    Relation.EqvGen Move (point hζ ha hv) (point hζ ha (h.valid hv)) := by
  induction h with
  | start => exact .refl _
  | translate _ u v ih =>
    exact .trans _ _ _ ih (.rel _ _ (Or.inl
      ⟨Multiplicative.ofAdd u, Multiplicative.ofAdd v, rfl⟩))
  | dilate _ hm ih =>
    exact .trans _ _ _ ih (.rel _ _ (Or.inr (Or.inl ⟨timeEquiv hm, rfl⟩)))
  | scale _ hk ih =>
    exact .trans _ _ _ ih (.rel _ _ (scale_move hζ a _ hk))
  | first _ ih =>
    exact .trans _ _ _ ih (.rel _ _ (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl (Prod.ext (adjoint_value hζ _) rfl)))))))
  | second _ ih =>
    exact .trans _ _ _ ih (.rel _ _ (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Prod.ext rfl (adjoint_value hζ _))))))))
  | swap _ ih =>
    exact .trans _ _ _ ih (.rel _ _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))

end ConductorDescent.Census
