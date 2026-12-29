module

public import Cyc22DigitsLabelCentralFlatJetDuoTrace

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

theorem to_duo (hy : Clean y) (m : Duo u v h k N) {b : Vec ℂ}
    (p : DuoTrace q y t u v h k N b) : ∃ A B, DuoAt q y t u v h k N A B := by
  obtain ⟨α,β,he⟩ := p.holes
  let M := train q 0 y b
  let G := twoPulses N h k α β M
  have hu : M u = 0 := by unfold M; rw [train,sub_zero,p.first]
  have hv : M v = 0 := by unfold M; rw [train,sub_zero,p.second]
  have hz (i : Fin 3) : synth q G (t i) = 0 := by
    change synth q (twoPulses N h k α β M) (t i) = 0
    rw [pulses_value]
    exact sub_eq_zero.mpr (he i).symm
  refine ⟨synth q G,synth q M,?_,train_support q 0 y b,?_,?_,
    fun e => train_active q 0 hy p.active e.2⟩
  · intro x hx
    apply Finset.mem_compl.mpr
    simp only [Sites,Finset.mem_insert,Finset.mem_singleton]
    rintro (rfl|rfl|rfl)
    · exact hx (hz 0)
    · exact hx (hz 1)
    exact hx (hz 2)
  · intro r hr
    have ha : G r = -M r := two_positive N h k α β M hr
    rw [ft_add,Pi.add_apply,ft_synth,ft_synth,ha,mul_neg,neg_add_cancel]
  intro r hr
  have ha : G r = M r := two_negative m α β hu hv hr
  rw [ft_sub,Pi.sub_apply,ft_synth,ft_synth,ha,sub_self]

/-- Necessity and converse for the original ordered masks,
including both choices of each physical parity. -/
theorem exact_trace (q : C22ProjectiveRoot) (b c : Bool)
    (hy : Clean y) (ht : Clean t) (m : Duo u v h k N) :
    (c22OrderedFourierMinor q (pairedRow b (Sites t) (Sites y))
      (duoColumn c u v h k N)).rank = 10 ↔ ∃ z, DuoTrace q y t u v h k N z := by
  rw [channels_iff (three_data b (three_keys ht) (three_keys hy)).1 (m.data c).1
    (duo_fits b c hy ht m) (place_sides b _ _) (place_sides c _ _)]
  constructor
  · rintro ⟨A,B,w⟩
    exact ⟨_,from_duo hy ht m w⟩
  rintro ⟨z,p⟩
  exact to_duo hy m p

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
