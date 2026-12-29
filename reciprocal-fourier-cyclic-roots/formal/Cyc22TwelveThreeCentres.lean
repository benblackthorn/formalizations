module

public import Cyc22TwelvePattern
public import Cyc22TwelveGauss

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
noncomputable section
open scoped BigOperators

/-- Representation of the modulated character difference by two waves on the given set. -/
@[expose] def waves (q : C22ProjectiveRoot) (C : Finset K) (h k z : K) : Prop :=
  ∃ d e : ℂ, ∀ x ∈ C, phase q (-(x*z)) * (chi x - phase q z * chi (x-1)) =
    d * phase q (-(x*h)) + e * phase q (-(x*k))

theorem character_waves (q : C22ProjectiveRoot) {C : Finset K} {h k z : K}
    (hC : 1 < C.card) (h0 : h ≠ 0) (k0 : k ≠ 0) (hk : h ≠ k) :
    doubled q C h k (fun y => chi (y-z)) ↔ waves q C h k z := by
  rw [double_four_point q hC h0 k0 hk]
  constructor
  · rintro ⟨d,e,hd⟩
    refine ⟨d / tau q,e / tau q,fun x hx => ?_⟩
    have h1 := hd x hx
    rw [shifted_difference] at h1
    apply mul_left_cancel₀ (tau_ne q)
    have cancel (a : ℂ) : tau q * (a / tau q) = a := by
      rw [mul_comm, div_mul_cancel₀ _ (tau_ne q)]
    rw [h1, mul_add, ← mul_assoc (tau q), ← mul_assoc (tau q), cancel, cancel]
  · rintro ⟨d,e,hd⟩
    refine ⟨tau q * d,tau q * e,fun x hx => ?_⟩
    rw [shifted_difference,hd x hx]
    ring

theorem ordered_waves (q : C22ProjectiveRoot) {U V : Shore}
    (r : RowFrame U) (c : ColumnFrame V) {z : K}
    (hz : pattern (c.left r.w) (c.right r.w) (c.bias r.w) z) :
    (c22OrderedFourierMinor q U V).rank < U.card ↔
    waves q r.omissions (c.left r.w) (c.right r.w) z := by
  obtain ⟨hl,hr,he⟩ := c.separated r.unit
  exact (physical_slots q r c).trans ((double_character q r.omissions hz).trans
    (character_waves q (by rw [r.omitted_size]; decide) hl hr he))

/-- Literal double-residue branch with no external sign or frame premise. -/
theorem physical_three_centres (q : C22ProjectiveRoot) (p : Masks) :
    p ∈ branch q 7 1 ↔ Fits p ∧
      ∃ (r : RowFrame p.1) (c : ColumnFrame p.2) (z : K),
        pattern (c.left r.w) (c.right r.w) (c.bias r.w) z ∧
        waves q r.omissions (c.left r.w) (c.right r.w) z := by
  constructor
  · intro h
    obtain ⟨hf,r,c,hs⟩ := (physical_double_iff q p).mp h
    obtain ⟨z,hz⟩ := actual_pattern h r c
    exact ⟨hf,r,c,z,hz,(ordered_waves q r c hz).mp ((original_four_iff q r c).mpr hs)⟩
  · rintro ⟨hf,r,c,z,hz,hw⟩
    exact (physical_double_iff q p).mpr
      ⟨hf,r,c,(original_four_iff q r c).mp ((ordered_waves q r c hz).mpr hw)⟩

end
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
