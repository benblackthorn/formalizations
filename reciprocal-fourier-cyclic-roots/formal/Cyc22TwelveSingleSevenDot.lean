module

public import Cyc22TwelveSingleSevenScale
public import Cyc22TwelveSingleSevenInversion
import Cyc22TwelveDot
import Mathlib.Data.Fintype.BigOperators

/-! Resolve the original two minority coefficients without absorbing a change of parity into the
  root. -/

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
namespace SingleSeven

open Legendre.Kary.Signed.Laurent.FourierNewton

variable {U V : Shore}

theorem two_entries (q : C22ProjectiveRoot) (r : RowFrame U) (c : Hole V)
    (d : r.Index → ℂ) (f : K → ℂ)
    (hf : ∀ x ∈ r.omissions, f x = 0)
    (hm : ∀ i : ↥r.majorSites, d (.inl i) = f i.val) (j : ↥V) :
    (∑ i, d i * reduced q r c i j) = signal q f (column r c j) +
      stamp r c (column r c j) *
        (d (.inr false) + d (.inr true) * phase q (column r c j)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_bool]
  simp only [reduced, coord, shade, one_mul, zero_mul, phase_zero, mul_one]
  rw [RowFrame.sum_major (r := r) q d f hf hm]
  ring

theorem all_entries (q : C22ProjectiveRoot) (r : RowFrame U) (c : Hole V)
    (d : r.Index → ℂ) (f : K → ℂ)
    (hf : ∀ x ∈ r.omissions, f x = 0)
    (hm : ∀ i : ↥r.majorSites, d (.inl i) = f i.val) :
    (∀ j, (∑ i, d i * reduced q r c i j) = 0) ↔
      ∀ v : K, v ≠ 0 → signal q f v =
        stamp r c v * (-d (.inr false) + -d (.inr true) * phase q v) := by
  constructor
  · intro h v hv
    obtain ⟨j,hj⟩ := column_full r c hv
    have he := h j
    rw [two_entries q r c d f hf hm, hj] at he
    linear_combination he
  · intro h j
    rw [two_entries q r c d f hf hm, h _ (column_ne r c j)]
    ring

end SingleSeven
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
end
