module

public import BHT11ClockLane
public import BHT11ShiftFlow
public import BHC5FourierLetter
public import Mathlib.Data.Fintype.Pi

import Mathlib.Algebra.BigOperators.Ring.Finset

public section

noncomputable section
namespace Butson.ShiftChart.Tower

variable {ℓ : ℕ} [Fact ℓ.Prime]
open Butson.PrimeClock Butson.FourierLetter

/-- A word of prime-field residues indexing the added Fourier factors. -/
abbrev WAt (ℓ : ℕ) (r : ℕ) := Word ℓ r
/-- Mode label consisting of two frequency words and one seed frequency. -/
abbrev KeyAt (ℓ : ℕ) (r : ℕ) := WAt ℓ r × WAt ℓ r × (ZMod ℓ)
/-- A physical index combining a seed site and a prime-field word. -/
abbrev SiteAt (ℓ : ℕ) (r : ℕ) := (AxisAt ℓ) × WAt ℓ r
/-- Complex array on the full product of seed and Fourier sites. -/
abbrev TableAt (ℓ : ℕ) (r : ℕ) := Matrix (SiteAt ℓ r) (SiteAt ℓ r) ℂ
/-- One three-coordinate amplitude for each mode label. -/
abbrev ShelfAt (ℓ : ℕ) (r : ℕ) := KeyAt ℓ r → (VAt ℓ)

variable {r : ℕ} {ξ : ℂ}

/-- Sum of component products of two prime-field words. -/
@[expose] def dot (a b : WAt ℓ r) : ZMod ℓ := ∑ i, a i * b i

theorem dot_flip (a b : WAt ℓ r) : dot a b = dot b a := by
  unfold dot
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

theorem dot_sub (a b c : WAt ℓ r) : dot (a-b) c = dot a c - dot b c := by
  simp only [dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem dot_add (a b c : WAt ℓ r) : dot a (b+c) = dot a b + dot a c := by
  simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem dot_scale (a b : WAt ℓ r) (t : ZMod ℓ) : dot (t • a) b = t * dot a b := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem dot_right (a b c : WAt ℓ r) : dot a (b-c) = dot a b - dot a c := by
  simp only [dot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem wave_dot (hz : IsPrimitiveRoot ξ ℓ) (a b : WAt ℓ r) :
    wave ξ a b = tone ξ (dot a b) := by
  have h (s : Finset (Fin r)) :
      (∏ i ∈ s, tone ξ (a i*b i)) = tone ξ (∑ i ∈ s, a i*b i) := by
    induction s using Finset.induction_on with
    | empty => simp [tone]
    | @insert j s hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, tone_add hz]
  exact h Finset.univ

/-- Character exponent combining the two word dot products and the seed frequency product. -/
@[expose] def pairK (a b : KeyAt ℓ r) : ZMod ℓ :=
  dot a.1 b.1 + dot a.2.1 b.2.1 + a.2.2*b.2.2

theorem pair_flip (a b : KeyAt ℓ r) : pairK a b = pairK b a := by
  unfold pairK
  rw [dot_flip a.1 b.1, dot_flip a.2.1 b.2.1, mul_comm]

/-- Number of mode labels, viewed as a complex normalization factor. -/
def volume (ℓ r : ℕ) : ℂ := (ℓ:ℂ)^r * ((ℓ:ℂ)^r * ℓ)

theorem volume_ne (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ) : volume ℓ r ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne ℓ)))
    (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne ℓ)))
      (Nat.cast_ne_zero.mpr (NeZero.ne ℓ)))

private theorem three_sums {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (f : I → ℂ) (g : J → ℂ) (h : K → ℂ) :
    (∑ x : I × J × K, f x.1 * (g x.2.1 * h x.2.2)) =
    (∑ a, f a) * ((∑ b, g b) * (∑ c, h c)) := by
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro a _
  rw [Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro b _
  rw [Finset.mul_sum, Finset.mul_sum]

theorem pair_delta (hz : IsPrimitiveRoot ξ ℓ) (x y : KeyAt ℓ r) :
    (∑ a : KeyAt ℓ r, tone ξ (pairK x a - pairK y a)) =
    if x=y then volume ℓ r else 0 := by
  obtain ⟨i,j,h⟩ := x
  obtain ⟨k,l,t⟩ := y
  calc
    _ = ∑ a : KeyAt ℓ r, wave ξ (i-k) a.1 *
        (wave ξ (j-l) a.2.1 * tone ξ ((h-t)*a.2.2)) := by
      refine Finset.sum_congr rfl ?_
      intro a _
      rw [wave_dot hz, wave_dot hz, ← tone_add hz, ← tone_add hz]
      apply congrArg (tone ξ)
      simp only [pairK, dot_sub]
      ring
    _ = _ := by
      rw [three_sums (wave ξ (i-k)) (wave ξ (j-l)) (fun b : ZMod ℓ => tone ξ ((h-t)*b)),
        select_sum hz i k, select_sum hz j l, tone_sum hz]
      by_cases e : i=k <;> by_cases f : j=l <;> by_cases g : h=t <;>
        simp [volume, sub_eq_zero, e, f, g]

end Butson.ShiftChart.Tower
end
