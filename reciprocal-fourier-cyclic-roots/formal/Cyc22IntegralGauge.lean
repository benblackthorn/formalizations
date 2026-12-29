module

public import Cyc22IntegralFaces

/-! A common scalar gauge for the quotient faces, without inverting a nilpotent. -/

public section

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
namespace IntegralJet

open Polynomial

variable {U V : Keys} {u : IntegralDual U} {v : IntegralDual V}
  {Q : Quad} {a b : Weights}

/-- Common scalar rescaling of the weight sequence. -/
@[expose] noncomputable def tune (c : F[X]) (w : Weights) : Weights :=
  fun i => c * w i

theorem tune_bundle (u : IntegralDual U) (a : Weights) (c : F[X]) (z : F) :
    bundle u (tune c a) z = c * bundle u a z := by
  rw [bundle, bundle, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun _ _ => ?_)
  rw [tune, mul_left_comm]

private theorem tune_constant (c : F[X]) (a : Weights) (i : ℕ) :
    (tune c a i).coeff 0 = c.coeff 0 * (a i).coeff 0 := by
  simp [tune, coeff_mul]

theorem RankSeries.tune_both (h : RankSeries u v Q a b)
    {c : F[X]} (hc : c.coeff 0 ≠ 0) : RankSeries u v Q (tune c a) (tune c b) := by
  constructor
  · rw [tune, h.first, mul_zero]
  · rw [tune, h.second, mul_zero]
  · rw [tune_constant]
    exact mul_ne_zero hc h.unit
  · intro s
    rw [tune_bundle, tune_bundle, mul_left_comm (C _), ← mul_add]
    exact dvd_mul_of_dvd_right (h.signed s) c

private theorem flatten (P : F[X]) (hp : P.coeff 0 ≠ 0) :
    ∃ c : F[X], c.coeff 0 = 1 ∧ ∀ j : ℕ, 0 < j → j ≤ 4 → (c * P).coeff j = 0 := by
  let q := C ((P.coeff 0)⁻¹)
  let s := 1 - q * P
  have hs : X ∣ s := by
    have he : X ^ 1 ∣ s := by
      apply X_pow_dvd_iff.mpr
      intro n hn
      have : n = 0 := by omega
      rw [this, show s = 1 - C ((P.coeff 0)⁻¹) * P from rfl,
        coeff_sub, coeff_C_mul, inv_mul_cancel₀ hp]
      simp
    rwa [pow_one] at he
  let c := 1 + s + s ^ 2 + s ^ 3 + s ^ 4
  have he : c * P - C (P.coeff 0) = -(C (P.coeff 0) * s ^ 5) := by
    have ek : C (P.coeff 0) * (1 - s) = P := by
      dsimp [s, q]
      rw [sub_sub_cancel, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hp, map_one, one_mul]
    calc
      _ = c * (C (P.coeff 0) * (1 - s)) - C (P.coeff 0) := by rw [ek]
      _ = _ := by dsimp [c]; ring
  have hd : X ^ 5 ∣ c * P - C (P.coeff 0) := by
    obtain ⟨d, hd⟩ := hs
    rw [he, hd]
    exact ⟨-(C (P.coeff 0) * d ^ 5), by ring⟩
  have hcoef (j : ℕ) (hj : j < 5) : (c * P).coeff j = (C (P.coeff 0)).coeff j := by
    have e := X_pow_dvd_iff.mp hd j hj
    rwa [coeff_sub, sub_eq_zero] at e
  refine ⟨c, ?_, ?_⟩
  · have e := hcoef 0 (by decide)
    apply mul_right_cancel₀ hp
    simpa [coeff_mul] using e
  · intro j hj hk
    rw [hcoef j (by omega)]
    simp [coeff_C, hj.ne']

/-- Normalization of the two leading polynomial weights at zero. -/
structure Flat (u : IntegralDual U) (v : IntegralDual V) (Q : Quad)
    (a b : Weights) : Prop extends RankSeries u v Q a b where
  large : (a 5).coeff 0 = 1
  small : (b 2).coeff 0 ≠ 0 → ∀ j : ℕ, 0 < j → j ≤ 4 → (b 2).coeff j = 0

theorem flat_gauge (h : RankSeries u v Q a b) : ∃ a b, Flat u v Q a b := by
  let c := C (((a 5).coeff 0)⁻¹)
  have hc : c.coeff 0 ≠ 0 := by
    change (C (((a 5).coeff 0)⁻¹)).coeff 0 ≠ 0
    simpa using inv_ne_zero h.unit
  let r := tune c a
  let s := tune c b
  have e : RankSeries u v Q r s := h.tune_both hc
  have ht : (r 5).coeff 0 = 1 := by
    change (C (((a 5).coeff 0)⁻¹) * a 5).coeff 0 = 1
    rw [coeff_C_mul, inv_mul_cancel₀ h.unit]
  by_cases hs : (s 2).coeff 0 = 0
  · exact ⟨r, s, e, ht, fun hn => False.elim (hn hs)⟩
  obtain ⟨d, hd, hf⟩ := flatten _ hs
  have hn : d.coeff 0 ≠ 0 := by rw [hd]; exact one_ne_zero
  refine ⟨tune d r, tune d s, e.tune_both hn, ?_, fun _ => hf⟩
  rw [tune_constant, hd, ht, one_mul]

end IntegralJet
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
