module

public import Cyc22RestTwoZeros

/-! Exact inversion on three frequencies with independent row and frequency centers. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

theorem field_size : Fintype.card F = 11 := ZMod.card 11

theorem inverse_value (q : C22ProjectiveRoot) (S : Signal) (x : F) :
    (∑ r : F, ft q S r * capWave q (-(r*x))) = 11*S x := by
  simp_rw [ft_wave, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hs (y : F) :
      (∑ r : F, S y * capWave q (r*y) * capWave q (-(r*x))) =
        S y * ∑ r : F, capWave q (r*(y-x)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [mul_assoc, ← capWave_add, mul_sub, sub_eq_add_neg]
  simp_rw [hs]
  rw [Finset.sum_eq_single x]
  · simp only [sub_self, mul_zero, capWave_zero, Finset.sum_const, Finset.card_univ,
      field_size, nsmul_eq_mul]
    norm_num; ring
  · intro y _ hy
    rw [capWave_sum q (sub_ne_zero.mpr hy), mul_zero]
  · simp

theorem supported_three {S : Signal} {u v w : F} (h : Within {u,v,w} S)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (g : F → ℂ) :
    (∑ r : F, S r*g r) = S u*g u + (S v*g v + S w*g w) := by
  have he : (∑ r ∈ ({u,v,w} : Keys), S r*g r) = ∑ r : F, S r*g r := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have hz : S i = 0 := by
      by_contra hc
      exact hi (h i hc)
    rw [hz, zero_mul]
  rw [← he]
  simp [huv, huw, hvw]

/-- Linear combination of the three waves along the selected rays. -/
@[expose] noncomputable def raySum (q : C22ProjectiveRoot) (i j k : F)
    (L M N : ℂ) (v : F) : ℂ :=
  L * capWave q (-(i*v)) + M * capWave q (-(j*v)) + N * capWave q (-(k*v))

/-- Translated signal modulated by a wave and multiplied by eleven. -/
@[expose] noncomputable def centeredSignal (q : C22ProjectiveRoot) (S : Signal)
    (c e v : F) : ℂ := 11*S (c+v)*capWave q (e*v)

/-- Fourier coefficient at a shifted index with the center phase removed. -/
@[expose] noncomputable def slot (q : C22ProjectiveRoot) (S : Signal)
    (c e i : F) : ℂ := ft q S (e+i) * capWave q (-((e+i)*c))

theorem centered_expansion {q : C22ProjectiveRoot} {S : Signal} {e i j k : F}
    (hi : i ≠ j) (hj : i ≠ k) (hk : j ≠ k)
    (hs : Within {e+i,e+j,e+k} (ft q S)) (c v : F) :
    raySum q i j k (slot q S c e i) (slot q S c e j) (slot q S c e k) v =
      centeredSignal q S c e v := by
  have he := supported_three hs (by simpa using hi) (by simpa using hj)
    (by simpa using hk) (fun r => capWave q (-(r*(c+v))))
  have shift (r : F) : slot q S c e r * capWave q (-(r*v)) =
      ft q S (e+r) * capWave q (-((e+r)*(c+v))) * capWave q (e*v) := by
    unfold slot
    rw [mul_assoc, mul_assoc, ← capWave_add, ← capWave_add]
    congr 2
    ring
  unfold centeredSignal raySum
  rw [← inverse_value q S (c+v), he, shift, shift, shift]
  ring

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble
