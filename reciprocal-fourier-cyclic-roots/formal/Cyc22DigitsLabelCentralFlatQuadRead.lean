module

public import Cyc22DigitsLabelCentralFlatQuadFrequency
import Mathlib.Data.Finset.BooleanAlgebra

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (sign scale gauss_eval)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {h r v a : F} {d : Bool} {T Y D : Keys}
  {y t : Quartet} {z : Four ℂ} {A B : Signal}

theorem residual4_support (h : F)
    (he : ∀ x, residual4 q (tone d) y z x = 0 ↔ x ∈ D) :
    live (plain4A q h d y z) = Dᶜ := by
  ext x
  have hh : plain4A q h d y z x = 0 ↔ x ∈ D := by
    rw [← he,← residual4_read q (tone d) h,mul_eq_zero,
      or_iff_left (capWave_ne q _)]
  rw [live_mem,Finset.mem_compl]
  exact not_congr hh

open Classical in
/-- Number of nonzero positions including the distinguished coordinate. -/
@[expose] def weight4 (z : Four ℂ) : ℕ :=
  (activeSlots z.2).card + if z.1 = 0 then 0 else 1

open Classical in
/-- D counts all majority zeros including the four omissions;
j counts zero entries of the same ordered coefficient word. -/
theorem quiet4_read (b c : Bool) (h : F) (ht : T.card = 4) (hy : Separated y)
    (p : Quiet4 q d y T z) (hs : Steady4 q z)
    (he : ∀ x, residual4 q (tone d) y z x = 0 ↔ x ∈ D)
    {j : ℕ} (hk : weight4 z + j = 4) :
    lineBin q (pairedRow b T (positions y),physicalColumn (c,h,d)) =
      (D.card - 4 + j,if total4 z = 0 then 1 else 0) := by
  classical
  have h₀ : T ⊆ D := fun x hx => (he x).mp (p.off x hx)
  have h₁ := Finset.card_le_card h₀
  have h₂ := Finset.card_le_univ D
  rw [ZMod.card] at h₂
  rw [(four_read b c h ht hy p).2.2,channelBin]
  apply Prod.ext
  · change 11 - ((live (plain4A q h d y z)).card + (live (plain4B q h y z)).card) = _
    have hc : (live (plain4B q h y z)).card = weight4 z := live_count q h hy z
    rw [residual4_support h he,hc,Finset.card_compl,ZMod.card]
    change 11 - (11 - D.card + weight4 z) = D.card - 4 + j
    omega
  have hh := synth_count q (palette_sound h d) (train4 q h y z)
  unfold plain4A plain4B
  simp only [hh,live_wave4 hy p.ne hs]
  by_cases hu : total4 z = 0
  · simp only [ite_eq_left hu,Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ,ZMod.card]
  simp only [ite_eq_right hu,Finset.card_univ,ZMod.card]

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
