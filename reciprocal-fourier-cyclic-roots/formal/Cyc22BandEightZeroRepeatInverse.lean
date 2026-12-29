module

public import Cyc22TwelveInversion

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators Classical
open Legendre.Kary.Signed.Laurent.FourierNewton
open AdjFold.Twelve (phase signal dual invert inverse_left reconstruct)

noncomputable section

namespace BandEight.ZeroRepeat

/-- C and N are the actual two column-key sets, H is their complement.
No shared column or pivot is chosen. Values on H are not constrained here. -/
@[expose] def pack (q : C22ProjectiveRoot) (C N : Finset K)
    (b : K → ℂ) (tail : K → ℂ) (v : K) : ℂ :=
  if v ∈ C then 0 else if v ∈ N then 2 * signal q b v else tail v

theorem signal_add_at (q : C22ProjectiveRoot) (f g : K → ℂ) (v : K) :
    signal q (f + g) v = signal q f v + signal q g v := by
  simp only [signal, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private theorem signal_sub_at (q : C22ProjectiveRoot) (f g : K → ℂ) (v : K) :
    signal q (f - g) v = signal q f v - signal q g v := by
  simp only [signal, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- The actual five-column candidate: H has three omitted keys, Y has two
minority keys in the width-eight specialization. Orders remain caller-owned. -/
@[expose] def inverseEntry (q : C22ProjectiveRoot) (Z H Y N : Finset K)
    (z : ↥Z) (j : ↥H ⊕ ↥Y) : ℂ :=
  match j with
  | .inl v => phase q (-(z.val * v.val))
  | .inr y =>
      2 * (∑ v ∈ N, phase q (-(z.val * v)) * phase q (y.val * v)) -
        if z.val = y.val then 11 else 0

/-- Before extracting coefficients: the exact supported signed Fourier line
is equivalent to the five inverse equations with the same minority amplitudes.
No classification, rank or cardinality premise enters. -/
theorem signed_inverse
    (q : C22ProjectiveRoot) (X C N : Finset K) (sep : Disjoint C N)
    (b tail : K → ℂ) :
    (∃ a : K → ℂ, (∀ z, z ∉ X → a z = 0) ∧
      (∀ v ∈ C, signal q a v + signal q b v = 0) ∧
      (∀ v ∈ N, signal q a v - signal q b v = 0) ∧
      (∀ v, v ∉ C → v ∉ N → signal q (a + b) v = tail v)) ↔
    (∀ z, z ∉ X → dual q (pack q C N b tail) z = 11 * b z) := by
  constructor
  · rintro ⟨a, sa, sc, sn, st⟩ z hz
    have read : pack q C N b tail = signal q (a + b) := by
      funext v
      by_cases hc : v ∈ C
      · rw [pack, ite_eq_left hc, signal_add_at, sc v hc]
      by_cases hn : v ∈ N
      · rw [pack, ite_eq_right hc, ite_eq_left hn, signal_add_at]
        have h := sn v hn
        linear_combination -h
      · rw [pack, ite_eq_right hc, ite_eq_right hn, st v hc hn]
    rw [read, inverse_left, Pi.add_apply, sa z hz, zero_add]
  · intro eq
    let g := pack q C N b tail
    let a := invert q g - b
    have read (v : K) : signal q a v = g v - signal q b v := by
      rw [show a = invert q g - b from rfl, signal_sub_at, reconstruct]
    refine ⟨a, ?_, ?_, ?_, ?_⟩
    · intro z hz
      change (11 : ℂ)⁻¹ * dual q g z - b z = 0
      have e : dual q g z = 11 * b z := eq z hz
      rw [e, ← mul_assoc, inv_mul_cancel₀ (by norm_num : (11 : ℂ) ≠ 0),
        one_mul, sub_self]
    · intro v hv
      have e : g v = 0 := by simp [g, pack, hv]
      rw [read v, e]
      linear_combination
    · intro v hv
      have hc : v ∉ C := fun h => Finset.disjoint_left.mp sep h hv
      have e : g v = 2 * signal q b v := by simp [g, pack, hc, hv]
      rw [read v, e]
      linear_combination
    · intro v hc hn
      have e : g v = tail v := by simp [g, pack, hc, hn]
      rw [signal_add_at, read v, e]
      linear_combination

end BandEight.ZeroRepeat

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
