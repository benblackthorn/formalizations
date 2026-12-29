module

public import Cyc22DigitsLabelCentralFlatJetDuoFromJets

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

/-- Only the two missing physical frequencies can carry
free corrections. Their amplitudes are not identified. -/
abbrev twoPulses (N : Keys) (h k : F) (α β : ℂ) (M : Signal) : Signal :=
  fun r => (if r = h then α else 0) + (if r = k then β else 0) - tint N M r

theorem duo_pulses (m : Duo u v h k N) (w : DuoAt q y t u v h k N A B) :
    ∃ α β : ℂ, ft q A = twoPulses N h k α β (ft q B) := by
  refine ⟨ft q A h + tint N (ft q B) h,ft q A k + tint N (ft q B) k,?_⟩
  funext r
  rw [twoPulses]
  by_cases hh : r = h
  · rw [hh,ite_eq_left rfl,ite_eq_right m.hk,add_zero,add_sub_cancel_right]
  by_cases hk : r = k
  · rw [hk,ite_eq_right m.hk.symm,ite_eq_left rfl,zero_add,add_sub_cancel_right]
  rw [ite_eq_right hh,ite_eq_right hk,zero_add,zero_sub,tint]
  by_cases hn : r ∈ N
  · have he := w.minus r (low_mem.mpr (.inr (.inr hn)))
    rw [ft_sub,Pi.sub_apply] at he
    rw [ite_eq_left hn,neg_neg]
    exact sub_eq_zero.mp he
  have he := w.plus r (high_mem.mpr ⟨hh,hk,hn⟩)
  rw [ft_add,Pi.add_apply] at he
  rw [ite_eq_right hn]
  exact eq_neg_of_add_eq_zero_left he

theorem pulse_sum (q : C22ProjectiveRoot) (r x : F) (α : ℂ) :
    (∑ a : F, (if a = r then α else 0) * capWave q (-(a*x))) =
      α * capWave q (-(r*x)) := by
  rw [Finset.sum_eq_single_of_mem r (Finset.mem_univ _)]
  · rw [ite_eq_left rfl]
  · intro a _ ha
    rw [ite_eq_right ha,zero_mul]

theorem pulses_value (q : C22ProjectiveRoot) (t : Labels) (N : Keys)
    (h k : F) (α β : ℂ) (M : Signal) (i : Fin 3) :
    synth q (twoPulses N h k α β M) (t i) =
      α*wave q (-t) h i+β*wave q (-t) k i-synth q (tint N M) (t i) := by
  simp only [twoPulses,synth,sub_mul,add_mul,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,minus_wave,pulse_sum]

theorem unplaced (q : C22ProjectiveRoot) (hy : Clean y) (hw : Within (Sites y) B) :
    train q 0 y (weightsAt B y) = ft q B := by
  funext r
  rw [train,sub_zero,triple_ft q hy hw]

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
