module

public import Cyc22DigitsLabelCentralFlatJetDuoFourth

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

theorem duo_power (m : Duo u v h k N) (hl : ({u,v,h,k} : Keys) = shiftMarked) (j : ℕ) :
    (u^j+v^j)+(h^j+k^j) = powerKey shiftMarked j := by
  rw [← hl,powerKey,unsignedPower,
    Finset.sum_insert (show u ∉ ({v,h,k} : Keys) by simp [m.uv,m.uh,m.uk]),
    Finset.sum_insert (show v ∉ ({h,k} : Keys) by simp [m.vh,m.vk]),
    Finset.sum_pair m.hk,add_assoc]

theorem duo_sum_fixed (m : Duo u v h k N) (hl : ({u,v,h,k} : Keys) = shiftMarked) :
    u+v = -(h+k) ∧ (u^2+v^2)+(h^2+k^2) = 10 := by
  have he := duo_power m hl 1
  simp only [pow_one,show powerKey shiftMarked 1 = 0 by decide] at he
  exact ⟨eq_neg_of_add_eq_zero_left he,(duo_power m hl 2).trans (by decide)⟩

/-- Listed alternatives for the two translated moment parameters. -/
abbrev shiftedKinds (a c : F) :=
  (a = 8 ∧ c = 0) ∨ (a = 2 ∧ c = 0) ∨
  (a = 5 ∧ c = 1) ∨ (a = 5 ∧ c = 9)

/-- Six unordered splits, retaining which side is doubled.
No order on the two holes is being imposed. -/
theorem shifted_kinds (m : Duo u v h k N) (hl : ({u,v,h,k} : Keys) = shiftMarked) :
    shiftedKinds (u^2+v^2) ((h+k)^2) := by
  have hz : (h+k)^2 = (u+v)^2 := by rw [(duo_sum_fixed m hl).1,neg_sq]
  rw [hz]
  have hu : u ∈ shiftMarked := by rw [← hl]; simp
  have hv : v ∈ shiftMarked := by rw [← hl]; simp
  have hn := m.uv
  simp only [shiftMarked,Finset.mem_insert,Finset.mem_singleton] at hu hv
  clear hl m
  revert hn
  rcases hu with rfl|rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl|rfl <;> decide

theorem choose_drift {a d c : F} (ha : a+d = 10) (hc : shiftedKinds a c) :
    ∃ i : Fin 5, ∀ y t : Labels, rawDrift a d c y t → driftInput i y t := by
  have hd : d = 10-a := eq_sub_iff_add_eq.mpr ((add_comm d a).trans ha)
  subst d
  rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [show (10 : F)-8 = 2 by decide]
    exact ⟨1,fun _ _ h => h⟩
  · rw [show (10 : F)-2 = 8 by decide]
    exact ⟨2,fun _ _ h => h⟩
  · rw [show (10 : F)-5 = 5 by decide]
    exact ⟨3,fun _ _ h => h⟩
  rw [show (10 : F)-5 = 5 by decide]
  exact ⟨4,fun _ _ h => h⟩

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
