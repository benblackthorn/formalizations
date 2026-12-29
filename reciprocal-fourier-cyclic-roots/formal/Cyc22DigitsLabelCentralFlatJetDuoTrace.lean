module

public import Cyc22DigitsLabelCentralFlatJetDuoPulses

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

variable {u v h k : F} {N : Keys} {q : C22ProjectiveRoot}
  {y t : Labels} {A B : Signal}

/-- Synthesized sign-adjusted signal sampled at the second triple. -/
abbrev relief (q : C22ProjectiveRoot) (N : Keys) (y t : Labels) (b : Vec ℂ) : Vec ℂ :=
  fun i => synth q (tint N (train q 0 y b)) (t i)

/-- Actual three-entry trace, two independent free amplitudes.
Neither the vanishing conditions nor the amplitudes refer to
a rank test on an unlabelled matrix. -/
structure DuoTrace (q : C22ProjectiveRoot) (y t : Labels) (u v h k : F)
    (N : Keys) (b : Vec ℂ) : Prop where
  active : b ≠ 0
  first : act (wave q y u) b = 0
  second : act (wave q y v) b = 0
  holes : ∃ α β : ℂ, ∀ i, relief q N y t b i =
    α*wave q (-t) h i+β*wave q (-t) k i

theorem from_duo (hy : Clean y) (ht : Clean t) (m : Duo u v h k N)
    (w : DuoAt q y t u v h k N A B) :
    DuoTrace q y t u v h k N (weightsAt B y) := by
  have hn := minority_ne w (majority_eight ht) (by rw [m.cover]; decide) hy
  have hp := (duo_pulse hy ht m w).2
  refine ⟨hn,?_,?_,?_⟩
  · rw [triple_ft q hy w.right]
    exact hp u (Finset.mem_insert_self _ _)
  · rw [triple_ft q hy w.right]
    exact hp v (by simp)
  obtain ⟨α,β,he⟩ := duo_pulses m w
  refine ⟨α,β,fun i => ?_⟩
  have hz : A (t i) = 0 :=
    not_ne_iff.mp (fun hu => Finset.mem_compl.mp (w.left _ hu) (in_sites t i))
  have hs := synth_ft q A (t i)
  rw [he,pulses_value,hz,mul_zero] at hs
  rw [relief,unplaced q hy w.right]
  exact (sub_eq_zero.mp hs).symm

theorem two_positive (N : Keys) (h k : F) (α β : ℂ) (M : Signal)
    {r : F} (hr : r ∈ highSide h k N) :
    twoPulses N h k α β M r = -M r := by
  obtain ⟨hh,hk,hn⟩ := high_mem.mp hr
  rw [twoPulses,ite_eq_right hh,ite_eq_right hk,zero_add,zero_sub,tint,ite_eq_right hn]

theorem two_negative (m : Duo u v h k N) (α β : ℂ) {M : Signal}
    (hu : M u = 0) (hv : M v = 0) {r : F} (hr : r ∈ lowSide u v N) :
    twoPulses N h k α β M r = M r := by
  have hh : r ≠ h := fun e => m.gap.2 (e ▸ hr)
  have hk : r ≠ k := fun e => m.turn.gap.2 (e ▸ hr)
  rw [twoPulses,ite_eq_right hh,ite_eq_right hk,zero_add,zero_sub,tint]
  by_cases hn : r ∈ N
  · rw [ite_eq_left hn,neg_neg]
  rw [ite_eq_right hn]
  rcases low_mem.mp hr with rfl|rfl|he
  · rw [hu,neg_zero]
  · rw [hv,neg_zero]
  exact False.elim (hn he)

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
