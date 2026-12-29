module

public import Cyc22DigitsLabelCentralFlatJetDuoPivot
import Mathlib.Algebra.BigOperators.Ring.Finset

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

/-- The signed mixed row after eliminating both free holes. -/
abbrev ribbon (q : C22ProjectiveRoot) (N : Keys) (y t : Labels) (h k : F) :=
  blend (fun a => dye N a * br (wave q (-t) h) (wave q (-t) k)
    (wave q (-t) a)) (wave q y)

theorem blend_action (w : F → ℂ) (f : F → Vec ℂ) (b : Vec ℂ) :
    act (blend w f) b = ∑ a, w a * act (f a) b := by
  simp only [act,blend,Finset.sum_mul,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem relief_wave (q : C22ProjectiveRoot) (N : Keys) (y t : Labels) (b : Vec ℂ) :
    relief q N y t b =
      blend (fun a => dye N a * act (wave q y a) b) (wave q (-t)) := by
  funext i
  rw [relief,synth,blend]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [← dye_tint,train,sub_zero,minus_wave]

theorem ribbon_action (q : C22ProjectiveRoot) (N : Keys) (y t : Labels)
    (h k : F) (b : Vec ℂ) :
    act (ribbon q N y t h k) b =
      br (wave q (-t) h) (wave q (-t) k) (relief q N y t b) := by
  rw [ribbon,blend_action,relief_wave,third_blend]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem trace_ribbon (ht : Clean t) (hk : h ≠ k) {b : Vec ℂ}
    (p : DuoTrace q y t u v h k N b) :
    br (wave q y u) (wave q y v) (ribbon q N y t h k) = 0 := by
  apply three_zero p.active p.first p.second
  rw [ribbon_action]
  exact (hole_span q hk ht _).mpr p.holes

theorem ribbon_trace (hy : Clean y) (ht : Clean t) (hu : u ≠ v) (hk : h ≠ k)
    (he : br (wave q y u) (wave q y v) (ribbon q N y t h k) = 0) :
    DuoTrace q y t u v h k N (axle (wave q y u) (wave q y v)) := by
  refine ⟨duo_axle q hu hy,(axle_kills _ _).1,(axle_kills _ _).2,?_⟩
  apply (hole_span q hk ht _).mp
  rw [← ribbon_action,axle_eval,← br_rotate]
  exact he

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
