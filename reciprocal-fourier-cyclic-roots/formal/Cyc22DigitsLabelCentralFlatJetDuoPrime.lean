module

public import Cyc22DigitsLabelCentralFlatJetDuoPin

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

theorem duo_pulse (hy : Clean y) (ht : Clean t) (m : Duo u v h k N)
    (w : DuoAt q y t u v h k N A B) : B ≠ 0 ∧ Zeros {u,v} (ft q B) := by
  constructor
  · intro he
    apply w.nontrivial
    exact zero_if_one_slice w.left w.right w.plus w.minus
      (by rw [majority_eight ht,three_keys hy,m.cover]; decide) (Or.inr he)
  rw [← m.doubles]
  exact (zeros_inter w.plus w.minus).2

theorem duo_minority (hy : Clean y) (ht : Clean t) (m : Duo u v h k N)
    (w : DuoAt q y t u v h k N A B) : live B = Sites y := by
  obtain ⟨hb,hz⟩ := duo_pulse hy ht m w
  ext x
  rw [live_mem]
  refine ⟨w.right x,?_⟩
  intro hx he
  have he' : Within ((Sites y).erase x) B := by
    intro r hr
    exact Finset.mem_erase.mpr ⟨fun e => hr (e.symm ▸ he),w.right _ hr⟩
  exact hb (prime_cut he' hz (by
    rw [Finset.card_erase_of_mem hx,three_keys hy,Finset.card_pair m.uv]))

/-- In a relation the only zeros of the minority transform
are the exact two doubles. -/
theorem duo_exact_pulse (hy : Clean y) (ht : Clean t) (m : Duo u v h k N)
    (w : DuoAt q y t u v h k N A B) (r : F) :
    ft q B r = 0 ↔ r ∈ ({u,v} : Keys) := by
  obtain ⟨hb,hz⟩ := duo_pulse hy ht m w
  refine ⟨?_,hz r⟩
  intro he
  by_contra hn
  exact hb (prime_cut w.right (fill_zero hz he) (by
    rw [three_keys hy,Finset.card_insert_of_notMem hn,Finset.card_pair m.uv]))

theorem duo_extra (hy : Clean y) (ht : Clean t) (m : Duo u v h k N)
    (w : DuoAt q y t u v h k N A B) {r : F}
    (hp : ft q (A+B) r = 0) (hm : ft q (A-B) r = 0) :
    r ∈ highSide h k N ∧ r ∈ lowSide u v N := by
  rw [ft_add,Pi.add_apply] at hp
  rw [ft_sub,Pi.sub_apply] at hm
  apply Finset.mem_inter.mp
  rw [m.doubles]
  exact (duo_exact_pulse hy ht m w r).mp (split_zero hp hm).2

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
