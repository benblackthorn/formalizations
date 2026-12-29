module

public import Cyc22SevenLayers
public import Cyc22PaleyDependence

/-!
# Positive loss on the same enlarged column mask
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

private theorem two_orders (α β : Fin 2) (h : α.val + β.val = 1) :
    (α = 0 ∧ β = 1) ∨ (α = 1 ∧ β = 0) := by
  rcases Nat.eq_zero_or_pos α.val with hz | hp
  · rw [hz, zero_add] at h
    exact .inl ⟨Fin.ext hz, Fin.ext h⟩
  · have he : α.val = 1 := le_antisymm ((Nat.le_add_right _ _).trans h.le) hp
    rw [he] at h
    have hz : β.val = 0 := add_left_cancel (h.trans (add_zero _).symm)
    exact .inr ⟨Fin.ext he, Fin.ext hz⟩

/-- Place the singleton in its true parity channel. The certificate uses the original
ordered Fourier powers on U and W, not a complementary pair. -/
theorem positive_on (q : C22ProjectiveRoot) (U W : Shore) (M : Finset F)
    (row : F → Fin 22) (j : Fin 22) (α : Fin 2)
    (hopp : α.val + (c22ActualSiteParity j).val = 1)
    (hrow : ∀ x ∈ M, c22ActualSiteParity (row x) = α ∧ c22ActualSiteResidue (row x) = x)
    (hm : ∀ x ∈ M, row x ∈ U) (hj : j ∈ U)
    (A : F → ℂ) (B : ℂ) (hb : B ≠ 0)
    (hw : ∀ c ∈ W, entrySum q M row j A B c = 0) : 0 < loss q (sites (U,W)) := by
  let P := major M A
  let Q := solo (c22ActualSiteResidue j) B
  obtain ⟨hP, hQ⟩ := layers_within U M row j α A B hrow hm hj
  have hn : Q ≠ 0 := by
    intro e
    have he := congrFun e (c22ActualSiteResidue j)
    change solo (c22ActualSiteResidue j) B (c22ActualSiteResidue j) = 0 at he
    rw [solo, ite_eq_left rfl] at he
    exact hb he
  have eq := layer_equation q M row j α A B hrow W hw
  have plus_zero (v : F) (hv : v ∈ keys W 0) : ft q (P+Q) v = 0 := by
    rw [layer_add]
    have e := eq 0 v hv
    simpa only [Fin.val_zero, Nat.mul_zero, pow_zero, one_mul] using e
  rcases two_orders α _ hopp with ⟨h₀, h₁⟩ | ⟨h₁, h₀⟩
  · rw [h₀] at hP
    rw [h₁] at hQ
    apply positive_of_channels (A := P) (B := Q)
    refine ⟨hP, hQ, plus_zero, ?_, fun h => hn h.2⟩
    intro v hv
    have e := eq 1 v hv
    rw [h₀, h₁] at e
    change (-1 : ℂ)^0 * layerPrice q P v + (-1 : ℂ)^1 * layerPrice q Q v = 0 at e
    rw [pow_zero, one_mul, pow_one, neg_one_mul] at e
    rw [layer_sub, sub_eq_add_neg]
    exact e
  · rw [h₁] at hP
    rw [h₀] at hQ
    apply positive_of_channels (A := Q) (B := P)
    refine ⟨hQ, hP, ?_, ?_, fun h => hn h.1⟩
    · intro v hv
      rw [add_comm Q P]
      exact plus_zero v hv
    · intro v hv
      have e := eq 1 v hv
      rw [h₁, h₀] at e
      change (-1 : ℂ)^1 * layerPrice q P v + (-1 : ℂ)^0 * layerPrice q Q v = 0 at e
      rw [pow_one, neg_one_mul, pow_zero, one_mul, add_comm] at e
      rw [layer_sub, sub_eq_add_neg]
      exact e

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne
end
