module

public import Cyc22IntegralWave

/-! A physical signal is recovered by its integral rows, with the determinant retained. -/

public section

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
namespace IntegralJet

open Polynomial

variable {Z : Keys}

theorem D_ne (u : IntegralDual Z) : (u.D : ℂ) ≠ 0 := by
  intro h
  have e : u.D = 0 := by exact_mod_cast h
  exact u.unit (by rw [e, Int.cast_zero])

/-- Complex power sum weighted by a signal on the residue set. -/
@[expose] noncomputable def powerSum (Z : Keys) (A : Signal) (r : ℕ) : ℂ :=
  ∑ x ∈ Z, A x * (x.val : ℂ) ^ r

/-- Signal power sum multiplied by the corresponding power of the wave displacement. -/
@[expose] noncomputable def multiplier (q : C22ProjectiveRoot)
    (Z : Keys) (A : Signal) (r : ℕ) : ℂ :=
  powerSum Z A r * (capWave q 1 - 1) ^ r

private theorem inverse_cast (u : IntegralDual Z) {x t : F} (hx : x ∈ Z) (ht : t ∈ Z) :
    (∑ r ∈ Finset.range Z.card, (x.val : ℂ) ^ r * (u.mu r t : ℂ)) =
      if x = t then (u.D : ℂ) else 0 := by
  have he := congrArg (fun n : ℤ => (n : ℂ)) (u.inverse x hx t ht)
  simpa only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast, apply_ite,
    Int.cast_zero] using he

theorem dual_signal (u : IntegralDual Z) (A : Signal) {t : F} (ht : t ∈ Z) :
    (∑ r ∈ Finset.range Z.card, powerSum Z A r * (u.mu r t : ℂ)) =
      (u.D : ℂ) * A t := by
  simp only [powerSum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm, Finset.sum_eq_single t]
  · rw [← Finset.mul_sum, inverse_cast u ht ht, ite_eq_left rfl, mul_comm]
  · intro x hx hxt
    rw [← Finset.mul_sum, inverse_cast u hx ht, ite_eq_right hxt, mul_zero]
  · exact fun e => False.elim (e ht)

theorem supported_ft (q : C22ProjectiveRoot) {A : Signal} (hA : Within Z A) (y : F) :
    ft q A y = ∑ x ∈ Z, A x * capWave q (y * x) := by
  rw [ft_wave]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro x _ hx
  rw [show A x = 0 from not_ne_iff.mp (fun e => hx (hA x e)), zero_mul]

theorem reconstruct (q : C22ProjectiveRoot) (u : IntegralDual Z)
    {A : Signal} (hA : Within Z A) (y : F) :
    (∑ r ∈ Finset.range Z.card,
      multiplier q Z A r * atInt (capWave q 1 - 1) (row u r y)) =
      (u.D : ℂ) * ft q A y := by
  calc
    _ = ∑ r ∈ Finset.range Z.card, ∑ t ∈ Z,
        powerSum Z A r * (u.mu r t : ℂ) * capWave q (y * t) := by
      refine Finset.sum_congr rfl (fun r hr => ?_)
      rw [multiplier, mul_assoc, wave_row q u (Finset.mem_range.mp hr), Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => (mul_assoc _ _ _).symm)
    _ = _ := by
      rw [Finset.sum_comm, supported_ft q hA, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun t ht => ?_)
      rw [← Finset.sum_mul, dual_signal u A ht, mul_assoc]

theorem multiplier_zero (q : C22ProjectiveRoot) {A : Signal} (hA : Within Z A) :
    multiplier q Z A 0 = ft q A 0 := by
  simp only [multiplier, powerSum, supported_ft q hA, zero_mul, capWave_zero,
    pow_zero, mul_one]

theorem multiplier_live (q : C22ProjectiveRoot) (u : IntegralDual Z)
    {A : Signal} (hA : Within Z A) (ha : A ≠ 0) :
    ∃ r < Z.card, multiplier q Z A r ≠ 0 := by
  by_contra hn
  apply ha
  refine prime_cut (q := q) hA (C := Finset.univ) ?_ (Finset.card_le_univ _)
  intro y _
  refine (mul_eq_zero.mp ((reconstruct q u hA y).symm.trans ?_)).resolve_left (D_ne u)
  refine Finset.sum_eq_zero (fun r hr => ?_)
  have he : multiplier q Z A r = 0 := by
    by_contra nz
    exact hn ⟨r, Finset.mem_range.mp hr, nz⟩
  rw [he, zero_mul]

end IntegralJet
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
