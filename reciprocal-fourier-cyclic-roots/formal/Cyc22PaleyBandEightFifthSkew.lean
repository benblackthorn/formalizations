module

public import Cyc22PaleyBandEightFifthCoincidence
import Mathlib.Data.Finset.Image

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenFive

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField SevenSix

/-- Centered triple at twice, once and negative three times the step. -/
@[expose] def hollow (d : F) : Keys := {2*d,d,-(3*d)}
/-- Translate of the centered triple by twice the step. -/
@[expose] def ink (d : F) : Keys := move (2*d) (hollow d)

theorem hollow_mem {x d : F} : x ∈ hollow d ↔ x=2*d ∨ x=d ∨ x= -(3*d) := by
  simp only [hollow,Finset.mem_insert,Finset.mem_singleton]

theorem ink_mem {x d : F} : x ∈ ink d ↔ x=4*d ∨ x=3*d ∨ x= -d := by
  rw [ink,move,hollow,Finset.image_insert,Finset.image_insert,Finset.image_singleton,
    show 2*d+2*d=4*d by ring,show 2*d+d=3*d by ring,show 2*d+ -(3*d)= -d by ring]
  simp only [Finset.mem_insert,Finset.mem_singleton]

theorem hollow_poly {x d : F} :
    cubic 0 ((2*d)^2) (2*(2*d)^3) x = 0 ↔ x ∈ hollow d := by
  have he : cubic 0 ((2*d)^2) (2*(2*d)^3) x = (x-2*d)*(x-d)*(x- -(3*d)) := by
    rw [cubic]
    have char11 : (11 : F) = 0 := by decide
    linear_combination (d^2*x-2*d^3)*char11
  rw [he,hollow_mem]
  simp only [mul_eq_zero,sub_eq_zero,or_assoc]

theorem recover_shape {h n : Three} {t : F} (hs : h.total = 0) (ht : t ≠ 0)
    (ha : h.second = t^2) (hb : h.product = 2*t^3)
    (hn : n.sites = move t h.sites) :
    ∃ d : F, d ≠ 0 ∧ h.sites = hollow d ∧ n.sites = ink d := by
  let d := 6*t
  have hd : d ≠ 0 := mul_ne_zero (by decide) ht
  have hv : t = 2*d := by
    dsimp only [d]
    have char11 : (11 : F) = 0 := by decide
    linear_combination -t*char11
  have he : h.sites = hollow d := by
    ext x
    rw [← h.roots x,hs,ha,hb,hv,hollow_poly]
  refine ⟨d,hd,he,?_⟩
  rw [hn,he,hv,ink]

end SevenFive

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
