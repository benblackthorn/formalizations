module

public import Cyclic22Phi11CoefficientReceiver

public section

/-! Comparison of the signed count vectors in the size-eleven argument.
The coefficient receiver gives equality up to one common additive constant.
The two zero-sum conditions remove that constant. No count or sign classification
is needed. -/

open Polynomial
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Phi11

variable {K : Type*} [Field K] [CharZero K] {ζ : K}

/-- Equal values at the same primitive root distinguish literal zero-sum words. -/
theorem aeval_eq_iff_coeffVector_eq_of_zero_sums (hζ : IsPrimitiveRoot ζ 11)
    (c d : Fin 11 → ℤ)
    (hc : (∑ i : Fin 11, c i) = 0) (hd : (∑ i : Fin 11, d i) = 0) :
    aeval ζ (ofCoeffVector c) = aeval ζ (ofCoeffVector d) ↔ c = d := by
  constructor
  · intro he
    have hn := (normalize11_eq_iff_aeval_eq hζ c d).mpr he
    let δ := c (Fin.last 10) - d (Fin.last 10)
    have hdiff (i : Fin 11) : c i - d i = δ := by
      by_cases hi : i.val < 10
      · let j : Fin 10 := ⟨i.val, hi⟩
        have hj : j.castSucc = i := Fin.ext rfl
        have h := congrFun hn j
        change c j.castSucc - c (Fin.last 10) = d j.castSucc - d (Fin.last 10) at h
        rw [hj] at h
        change c i - d i = c (Fin.last 10) - d (Fin.last 10)
        omega
      · have hib : i.val < 11 := i.isLt
        have hlast : i = Fin.last 10 := Fin.ext (by change i.val = 10; omega)
        rw [hlast]
    have htotal : (∑ i : Fin 11, (c i - d i)) = 0 := by
      rw [Finset.sum_sub_distrib, hc, hd, sub_self]
    have hconst : (∑ _ : Fin 11, δ) = 0 := by
      calc
        _ = ∑ i : Fin 11, (c i - d i) :=
          Finset.sum_congr rfl (fun i _ => (hdiff i).symm)
        _ = 0 := htotal
    have hmul : (11 : ℤ) * δ = 0 := by
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat]
        using hconst
    have hz : δ = 0 := (mul_eq_zero.mp hmul).resolve_left (by decide)
    funext i
    exact sub_eq_zero.mp ((hdiff i).trans hz)
  · intro h
    rw [h]

omit [CharZero K] in
private theorem aeval_ofCoeffVector_fin11 (c : Fin 11 → ℤ) :
    aeval ζ (ofCoeffVector c) = ∑ i : Fin 11, (c i : K) * ζ ^ i.val := by
  simp only [ofCoeffVector, map_sum, map_mul, aeval_C, aeval_X_pow]; rfl

/-- The corresponding equality for sums of literal signed exponent counts. -/
theorem signedCount_eval_eq_iff_of_zero_sums (hζ : IsPrimitiveRoot ζ 11)
    (c d : Fin 11 → ℤ)
    (hc : (∑ i : Fin 11, c i) = 0) (hd : (∑ i : Fin 11, d i) = 0) :
    ((∑ i : Fin 11, (c i : K) * ζ ^ i.val) =
      ∑ i : Fin 11, (d i : K) * ζ ^ i.val) ↔ c = d := by
  rw [← aeval_ofCoeffVector_fin11 (ζ := ζ) c, ← aeval_ofCoeffVector_fin11 (ζ := ζ) d]
  exact aeval_eq_iff_coeffVector_eq_of_zero_sums hζ c d hc hd

end Legendre.Kary.Signed.Cyclic22Phi11
