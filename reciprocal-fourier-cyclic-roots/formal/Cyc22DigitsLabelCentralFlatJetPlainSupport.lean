module

public import Cyc22DigitsLabelCentralFlatJetTripleRank
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {y : Labels} {z : Vec ℂ} {d : Bool}
  {T D : Keys} {j : ℕ}

theorem train_zero (hy : Clean y) (hz : z ≠ 0) (hs : SteadyVec q z) (h r : F) :
    train q h y z r = 0 ↔ act ones z = 0 ∧ r = h := by
  by_cases he : r = h
  · rw [he,train_center]
    exact (and_iff_left rfl).symm
  · exact iff_of_false (independent hy (sub_ne_zero.mpr he) hs hz) (fun e => he e.2)

open Classical in
theorem train_frequencies (hy : Clean y) (hz : z ≠ 0) (hs : SteadyVec q z) (h : F) :
    live (train q h y z) =
      if act ones z = 0 then Finset.univ.erase h else Finset.univ := by
  classical
  ext r
  rw [live_mem]
  by_cases he : act ones z = 0
  · rw [ite_eq_left he,Finset.mem_erase]
    simp only [Ne,train_zero hy hz hs,he,true_and,Finset.mem_univ,and_true]
  · rw [ite_eq_right he]
    simp only [Ne,train_zero hy hz hs,he,false_and,not_false_eq_true,Finset.mem_univ]

theorem residual_support (h : F)
    (he : ∀ x, residual q (tone d) y z x = 0 ↔ x ∈ D) :
    live (plainA q h d y z) = Dᶜ := by
  ext x
  have hh : plainA q h d y z x = 0 ↔ x ∈ D := by
    rw [← he,← residual_read q h y z (tone d),mul_eq_zero,
      or_iff_left (capWave_ne q _)]
  rw [live_mem,Finset.mem_compl]
  exact not_congr hh

open Classical in
/-- D contains all silent majority sites, including all three
actual omissions. j counts zero minority coefficients. -/
theorem quiet_read (b c : Bool) (h : F) (ht : T.card = 3) (hy : Clean y)
    (p : Quiet q d y T z) (hs : SteadyVec q z)
    (he : ∀ x, residual q (tone d) y z x = 0 ↔ x ∈ D)
    (hk : (activeSlots z).card + j = 3) :
    lineBin q (pairedRow b T (Sites y),physicalColumn (c,h,d)) =
      (D.card - 3 + j,if act ones z = 0 then 1 else 0) := by
  classical
  have h₀ : T ⊆ D := fun x hx => (he x).mp (p.off x hx)
  have h₁ := Finset.card_le_card h₀
  have h₂ := Finset.card_le_univ D
  rw [ZMod.card] at h₂
  rw [(ordered_triple b c h ht hy p).2.2,channelBin]
  apply Prod.ext
  · change 11 - ((live (plainA q h d y z)).card + (live (plainB q h y z)).card) = _
    rw [residual_support h he,plainB,train_live q h hy,
      Finset.card_image_of_injective _ (clean_inj hy),Finset.card_compl,ZMod.card]
    change 11 - (11 - D.card + (activeSlots z).card) = D.card - 3 + j
    omega
  · have hh := synth_count q (palette_sound h d) (train q h y z)
    unfold plainA plainB
    simp only [hh,train_frequencies hy p.ne hs]
    by_cases hu : act ones z = 0
    · simp only [ite_eq_left hu,Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ,ZMod.card]
    · simp only [ite_eq_right hu,Finset.card_univ,ZMod.card]

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
