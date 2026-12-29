module

public import RFT31P1827FullEnds
public import RFT31P1827ResidueCoefficients
public import RFT31Mu12Lift

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P1827Certificate

open Mu12Residue (bin weighted character)
open Mu12Lift (Integers inclusion liftedWeight)
open CyclicFibre LaurentImages

private theorem residue_weight (Q : Ideal Integers) [Q.IsPrime]
    (p : Nat) [CharP (Integers ⧸ Q) p] (hp : p = 2 ∨ p = 13)
    (a d : Nat → Int) (x w t : Integers) (hw : w ^ 26 = 1)
    (ht : t ^ 12 = 1) (k : Time)
    (ba : ∀ e, bin (residueCoeff Q a) e = 0)
    (bd : ∀ e, bin (residueCoeff Q d) e = 0)
    (hs : p = 2 → residueCoeff Q d = residueCoeff Q a ∨
      residueCoeff Q d = fun h => residueCoeff Q a (h + 13)) :
    Ideal.Quotient.mk Q (Mu12Lift.weight (fun h => a h.val) (fun h => d h.val) x w t k)
      = 1 := by
  let r := Ideal.Quotient.mk Q
  let X := r x
  let W := r w
  let T := r t
  have hw' : W ^ 26 = 1 := by simpa only [W, map_pow, map_one] using congrArg r hw
  have ht' : T ^ 12 = 1 := by simpa only [T, map_pow, map_one] using congrArg r ht
  have hp0 : (p : Integers ⧸ Q) = 0 := CharP.cast_eq_zero _ p
  have h26 : (26 : Integers ⧸ Q) = 0 := by
    rw [show (26 : Integers ⧸ Q) = 2 * 13 by norm_num]
    rcases hp with e | e
    · subst p
      norm_num only [Nat.cast_ofNat] at hp0
      rw [hp0, zero_mul]
    · subst p
      norm_num only [Nat.cast_ofNat] at hp0
      rw [hp0, mul_zero]
  have correction :
      weighted (residueCoeff Q a) (character W k) * (T - T ^ 11) +
      weighted (residueCoeff Q d) (character W k) * (T ^ 2 - T ^ 10) = 0 := by
    rcases hp with e | e
    · subst p
      exact Mu12Residue.correction_char2 _ _ _
        (Mu12Residue.character_half_period hw' k) (hs rfl) ht'
    · subst p
      exact Mu12Residue.correction_char13 _ _ _ 1 (W ^ k.val) _ _
        (fun h hh => by rw [Mu12Residue.character_parity_char13 hw' k h, ite_eq_left hh])
        (fun h hh => by rw [Mu12Residue.character_parity_char13 hw' k h, ite_eq_right hh])
        (ba true) (ba false) (bd true) (bd false)
  have horigin (h : Time) :
      (Mu12Lift.origin h : Integers ⧸ Q) = if h = 0 then 26 else -1 := by
    by_cases hh : h = 0 <;> simp [Mu12Lift.origin, hh]
  rw [Mu12Lift.map_weight]
  change Mu12Lift.weight _ _ X W T k = 1
  calc
    _ = ∑ h : Time,
        ((if h = 0 then 26 else -1) * character W k h +
          (1 + 2 * X) *
            ((residueCoeff Q a h * character W k h) * (T - T ^ 11) +
              (residueCoeff Q d h * character W k h) * (T ^ 2 - T ^ 10))) := by
      unfold Mu12Lift.weight
      apply Finset.sum_congr rfl
      intro h _
      rw [horigin]
      simp only [residueCoeff, map_intCast, character]
      ring
    _ = weighted (fun h => if h = 0 then 26 else -1) (character W k) +
        (1 + 2 * X) * (weighted (residueCoeff Q a) (character W k) * (T - T ^ 11) +
          weighted (residueCoeff Q d) (character W k) * (T ^ 2 - T ^ 10)) := by
      simp only [weighted, Finset.sum_add_distrib, Finset.sum_mul]
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ = _ := by
      rw [correction, Mu12Residue.baseline_one hw' h26 k, mul_zero, add_zero]

private theorem lifted_passes (a d : Nat → Int) {ξ ω t : ℂ}
    (hξ : IsPrimitiveRoot ξ 3) (hω : IsPrimitiveRoot ω 26) (ht : t ^ 12 = 1)
    (ba : ∀ (Q : Ideal Integers) e, bin (residueCoeff Q a) e = 0)
    (bd : ∀ (Q : Ideal Integers) e, bin (residueCoeff Q d) e = 0)
    (hs : ∀ (Q : Ideal Integers) [CharP (Integers ⧸ Q) 2],
      residueCoeff Q d = residueCoeff Q a ∨
        residueCoeff Q d = fun h => residueCoeff Q a (h + 13)) :
    P17.passes (Mu12Lift.weight (fun h => a h.val) (fun h => d h.val) ξ ω t) := by
  have h := P17.passes_of_two_residues
    (liftedWeight (fun h => a h.val) (fun h => d h.val) hξ hω ht)
    inclusion Mu12Lift.inclusion_injective (by
      intro p hp Q hQ hc k
      let : Q.IsPrime := hQ
      let : CharP (Integers ⧸ Q) p := hc
      apply residue_weight Q p hp a d _ _ _ (Mu12Lift.liftRoot_pow (by decide) hω)
        (Mu12Lift.liftPhase_pow ht) k (ba Q) (bd Q)
      intro e
      subst p
      exact hs Q)
  have eq : (fun k => inclusion (liftedWeight (fun h => a h.val)
      (fun h => d h.val) hξ hω ht k)) = Mu12Lift.weight
      (fun h => a h.val) (fun h => d h.val) ξ ω t :=
    funext (Mu12Lift.inclusion_liftedWeight _ _ hξ hω ht)
  rwa [eq] at h

private theorem weight_literal (a d : Nat → Int) (ξ ω : ℂ) {t : ℂ}
    (ht : t ^ 12 = 1) (k : Time) :
    Mu12Lift.weight (fun h => a h.val) (fun h => d h.val) ξ ω t k =
      P17.transform (lagPolynomial ξ t a d) ω k := by
  rw [Mu12Lift.weight_eq_reciprocal _ _ ξ ω ht k]
  apply Finset.sum_congr rfl
  intro h _
  by_cases hh : h = 0 <;> simp [Mu12Lift.origin, lagPolynomial, colourFactor, hh]

theorem passes18_mu12 (b : Bool) {ξ ω t : ℂ}
    (hξ : IsPrimitiveRoot ξ 3) (hω : IsPrimitiveRoot ω 26) (ht : t ^ 12 = 1) :
    P17.passes (actualPower 17 b ξ ω t) := by
  have eq := funext fun k => (literalPower18 b hξ hω (norm_of_mu12 ht) k).trans
    (weight_literal (a18 b) (a18 b) ξ ω ht k).symm
  rw [eq]
  exact lifted_passes _ _ hξ hω ht (fun Q e => (residue_bins Q b e).1)
    (fun Q e => (residue_bins Q b e).1) (fun Q => Or.inl rfl)

theorem passes27_mu12 (b : Bool) {ξ ω t : ℂ}
    (hξ : IsPrimitiveRoot ξ 3) (hω : IsPrimitiveRoot ω 26) (ht : t ^ 12 = 1) :
    P17.passes (actualPower 26 b ξ ω t) := by
  have eq := funext fun k => (literalPower27 b hξ hω (norm_of_mu12 ht) k).trans
    (weight_literal (a27one b) (a27two b) ξ ω ht k).symm
  rw [eq]
  exact lifted_passes _ _ hξ hω ht (fun Q e => (residue_bins Q b e).2.1)
    (fun Q e => (residue_bins Q b e).2.2) (fun Q => Or.inr (residue_half_shift Q b))

theorem fullEnds18_mu12 {ξ ω t : ℂ} (hξ : IsPrimitiveRoot ξ 3)
    (hω : IsPrimitiveRoot ω 26) (ht : t ^ 12 = 1) :
    fullEnds ω (started (17 : Fin 29) ξ t) :=
  fullEnds18_of_mu12_passes hξ hω ht (fun b => passes18_mu12 b hξ hω ht)

theorem fullEnds27_mu12 {ξ ω t : ℂ} (hξ : IsPrimitiveRoot ξ 3)
    (hω : IsPrimitiveRoot ω 26) (ht : t ^ 12 = 1) :
    fullEnds ω (started (26 : Fin 29) ξ t) :=
  fullEnds27_of_mu12_passes hξ hω ht (fun b => passes27_mu12 b hξ hω ht)

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P1827Certificate
