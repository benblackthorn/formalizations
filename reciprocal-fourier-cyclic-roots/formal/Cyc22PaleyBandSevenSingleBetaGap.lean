module

public import Cyc22PaleyBandSevenSingleBetaTotal
public import Cyc22PaleyBandSevenSingleHalfReadout
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace Single

open SevenField

namespace Factor

namespace Reciprocal

theorem gap_origin : origin .gap = -2 := by
  simp only [origin,Parity.Panel.centre,Parity.Panel.total,Parity.Kind.frame,
    Parity.Kind.u,Parity.Kind.v]; decide

theorem gap_mem (x : F) :
    x ∈ (panel .gap).points ↔ x = -2 ∨ x = -1 ∨ x = 1 ∨ x = 2 := by
  have h₀ : halfSlot .gap 0 = -2 := by rw [halfSlot,gap_origin,Nat.cast_zero,add_zero]
  have h₁ : halfSlot .gap 1 = -1 := by rw [halfSlot,gap_origin,Nat.cast_one]; ring
  have h₃ : halfSlot .gap 3 = 1 := by
    change origin .gap + 3 = 1
    rw [gap_origin]
    ring
  have h₄ : halfSlot .gap 4 = 2 := by
    change origin .gap + 4 = 2
    rw [gap_origin]
    ring
  rw [blank_iff]
  constructor
  · rintro ⟨n,h,rfl⟩
    change n = 0 ∨ n = 1 ∨ n = 3 ∨ n = 4 at h
    rcases h with rfl|rfl|rfl|rfl
    · exact .inl h₀
    · exact .inr (.inl h₁)
    · exact .inr (.inr (.inl h₃))
    · exact .inr (.inr (.inr h₄))
  · rintro (rfl|rfl|rfl|rfl)
    · exact ⟨0,.inl rfl,h₀⟩
    · exact ⟨1,.inr (.inl rfl),h₁⟩
    · exact ⟨3,.inr (.inr (.inl rfl)),h₃⟩
    · exact ⟨4,.inr (.inr (.inr rfl)),h₄⟩

theorem central_zero (q : C22ProjectiveRoot) {s : F} {A : Signal}
    (hs : s ≠ 0) (h : Within (orbit s) A) (h₀ : Initial (ft q A)) :
    (∑ x ∈ centralThree, ft q A x) = 0 := by
  have he := mean_zero q (orbit_ne_zero s hs) h
  have ht := adjacent_sum q hs h h₀
  obtain ⟨_,h₁,hn,h₂,hm⟩ := h₀
  rw [complete_sum,h₁,hn,h₂,hm] at he
  rw [centralThree,Finset.sum_insert (by decide : (0:F) ∉ ({5,-5} : Keys)),
    Finset.sum_insert (by decide : (5:F) ∉ ({-5} : Keys)),Finset.sum_singleton]
  linear_combination he - ht

end Reciprocal

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
