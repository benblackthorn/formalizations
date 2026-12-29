module

public import Cyc22DigitsLabelCentralFlatQuadSevenFocusing

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.BooleanAlgebra

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Seven

namespace Exterior

/-- One multiplier for every frequency tuple: changes of frequency
labels must never choose a different row transformation. -/
abbrev Gate (q : C22ProjectiveRoot) (y : Row F) (c : ℂ) (p : Row F → Series) : Prop :=
  ∀ x, Enc q ((patch q x y).det * c) (p x)

/-- Polynomial sign according to membership among the designated nodes. -/
abbrev stripeSeries (D J : Keys) (v : F) : Series :=
  if v ∈ Low.nodes D J then -1 else 1

theorem stripe_enc (q : C22ProjectiveRoot) (D J : Keys) (v : F) :
    Enc q (stripe D J v) (stripeSeries D J v) := by
  by_cases h : v ∈ Low.nodes D J
  · simpa [stripe,stripeSeries,h] using Enc.int q (-1)
  simpa [stripe,stripeSeries,h] using Enc.one q

variable {Y T D J : Keys} {y t : Row F} {q : C22ProjectiveRoot}
  {cy ct : ℂ} {p d : Row F → Series} {r s u h k l : F}

theorem one_read (f : Frame Y T D J) (w : Singular q Y T D J)
    (hy : Indexed y Y) (ht : Indexed t T)
    (ey : Gate q y cy p) (et : Gate q (-t) ct d)
    (hr : r ∈ J \ D) (hs : s ∈ J \ D) (hu : u ∈ J \ D)
    (hh : D \ J = {h,k,l}) (n : ℕ) (hn : n ≤ 6) :
    (∑ x, stripeSeries D J x * (p ![r,s,u,x] * d ![h,k,l,x])).coeff n = 0 := by
  obtain ⟨A,B,hw⟩ := w
  have hz := (channel_link f hw hy ht).single hr hs hu hh
  have he := Enc.sum Finset.univ _ _
    (fun x _ => (stripe_enc q D J x).mul ((ey ![r,s,u,x]).mul (et ![h,k,l,x])))
  refine he.annul ?_ hn
  simp only [patch_back]
  simp only [patch_blade]
  calc
    _ = (∑ x, stripe D J x *
          (blade (waveRow q y r) (waveRow q y s) (waveRow q y u) (waveRow q y x) *
           blade (backRow q t h) (backRow q t k) (backRow q t l) (backRow q t x))) *
        (cy*ct) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      ring
    _ = 0 := by rw [hz,zero_mul]

theorem two_read (f : Frame Y T D J) (w : Singular q Y T D J)
    (hy : Indexed y Y) (ht : Indexed t T)
    (ey : Gate q y cy p) (et : Gate q (-t) ct d)
    (hr : r ∈ J \ D) (hs : s ∈ J \ D) (hh : D \ J = {h,k})
    (n : ℕ) (hn : n ≤ 6) :
    (∑ x, ∑ v, (stripeSeries D J x * stripeSeries D J v) *
      (p ![r,s,x,v] * d ![h,k,x,v])).coeff n = 0 := by
  obtain ⟨A,B,hw⟩ := w
  have hz := (channel_link f hw hy ht).pair hr hs hh
  have he := Enc.sum Finset.univ _ _ (fun x _ => Enc.sum Finset.univ _ _
    (fun v _ => ((stripe_enc q D J x).mul (stripe_enc q D J v)).mul
      ((ey ![r,s,x,v]).mul (et ![h,k,x,v]))))
  refine he.annul ?_ hn
  simp only [patch_back]
  simp only [patch_blade]
  calc
    _ = (∑ x, ∑ v, (stripe D J x * stripe D J v) *
          (blade (waveRow q y r) (waveRow q y s) (waveRow q y x) (waveRow q y v) *
           blade (backRow q t h) (backRow q t k) (backRow q t x) (backRow q t v))) *
        (cy*ct) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => ?_
      ring
    _ = 0 := by rw [hz,zero_mul]

end Exterior

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
