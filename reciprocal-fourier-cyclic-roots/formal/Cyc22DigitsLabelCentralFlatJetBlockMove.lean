module

public import Cyc22DigitsLabelCentralFlatJetRekey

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

variable {h a : F} {N : Keys}

theorem change_block (ha : a ≠ 0) (hb : Blocked N) : Blocked (changeKeys h a N) := by
  have hu := pow_ne_zero 6 ha
  by_cases hz : Whole N flatWeight = 0
  · obtain ⟨hs,hq,hc⟩ := Or.resolve_left hb (not_not.mpr hz)
    have hc₀ (f : Labels → F) (b c : F) (hr : c ≠ 0)
        (he : ∀ x, f (changeThree h a x) = b + c*f x) (hp : Whole N f ≠ 0) :
        Whole (changeKeys h a N) f ≠ 0 := by
      rw [pull_linear h ha N f b c he,hz,mul_zero,zero_add]
      exact mul_ne_zero hu (mul_ne_zero hr hp)
    right
    exact ⟨hc₀ total (3*h) a ha (change_total h a) hs,
      hc₀ sqr 0 (a^2) (pow_ne_zero 2 ha)
        (fun x => by rw [zero_add,change_square]) hq,
      hc₀ cub 0 (a^3) (pow_ne_zero 3 ha)
        (fun x => by rw [zero_add,change_cube]) hc⟩
  · left
    have hh : Whole (changeKeys h a N) flatWeight = a^6 * Whole N flatWeight :=
      pull_whole h ha N flatWeight
    rw [hh]
    exact mul_ne_zero hu hz

theorem seed_family (i : Fin 9) (ha : a ≠ 0) :
    Blocked (changeKeys h a (plainSeed i)) :=
  change_block ha (seed_block i)

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
