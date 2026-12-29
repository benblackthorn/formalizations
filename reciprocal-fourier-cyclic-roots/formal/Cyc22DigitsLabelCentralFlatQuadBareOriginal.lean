module

public import Cyc22DigitsLabelCentralFlatQuadBareCover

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

namespace Unwind

variable {q : C22ProjectiveRoot} {a b : CoeffRow} {n i : ℕ}

variable {x w a₀ d : F} {p : Masks} {b₀ c₀ : Bool} {y t : Quartet} {N : Keys}

theorem back_actual (q : C22ProjectiveRoot) (hp : p ∈ flagBack) :
    p ∈ bareSix q ∧ lineBin q p = (0,0) ∧ lineBin q (other p) = (0,1) := by
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨hm,hd,he⟩ := front_actual q hs
  rw [other_twice]
  exact ⟨other_bare hm,he,hd⟩

theorem bare_iff (q : C22ProjectiveRoot) :
    bareSix q = flagFront ∪ flagBack ∧ Disjoint flagFront flagBack := by
  refine ⟨le_antisymm (bare_upper q) ?_,Finset.disjoint_left.mpr ?_⟩
  · intro p hp
    exact (Finset.mem_union.mp hp).elim (fun h => (front_actual q h).1)
      (fun h => (back_actual q h).1)
  intro p hp hs
  have he := (front_actual q hp).2.1.symm.trans (back_actual q hs).2.1
  exact (by decide : ((0,1) : ℕ × ℕ) ≠ (0,0)) he

theorem front_not_joint (q : C22ProjectiveRoot) (hp : p ∈ flagFront) :
    ¬ Joint q p := by
  obtain ⟨hm,hx,_⟩ := front_actual q hp
  intro h
  exact (by decide : ((0,1) : ℕ × ℕ) ≠ (0,0))
    (hx.symm.trans ((live_sector (Finset.mem_filter.mp hm).1).mp h.1))

theorem back_not_joint (q : C22ProjectiveRoot) (hp : p ∈ flagBack) :
    ¬ Joint q p := by
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hp
  intro h
  have he := h.2
  rw [other_twice] at he
  exact front_not_joint q hs ⟨he,h.1⟩

end Unwind

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
