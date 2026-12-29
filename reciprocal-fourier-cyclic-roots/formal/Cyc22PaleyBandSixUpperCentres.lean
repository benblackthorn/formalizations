module

public import Cyc22PaleyBandSixUpperTransport
public import Cyc22PaleyBandSixUpperPhysical
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace BandSix

open SixField

namespace Upper

open IntegralJet

theorem zero_sum {P : Keys} {k d : F} (hp : Cubic.tripleAt k P) (hd : d ≠ 0) :
    Cubic.tripleAt 0 (tone k d P) := by
  refine ⟨(tone_size k hd P).trans hp.1,?_⟩
  have hi : Function.Injective (fun x : F => (x-k)*d) := by
    intro x y h
    simpa only [sub_add_cancel] using congrArg (fun t => t+k) (mul_right_cancel₀ hd h)
  rw [tone,Finset.sum_image hi.injOn,← Finset.sum_mul,Finset.sum_sub_distrib,
    Finset.sum_const,hp.1,hp.2,nsmul_eq_mul]
  ring

/-- Existence of four-plus-two jet data for every pair of integral duals. -/
abbrev H4 (M P N : Keys) :=
  ∀ (u : IntegralDual M) (v : IntegralDual ({1,-1} : Keys)),
    ∃ a b c z d e, FourJet u v P N a b c z d e

/-- Existence of five-plus-one jet data for every pair of integral duals. -/
abbrev H5 (M P N : Keys) :=
  ∀ (u : IntegralDual M) (v : IntegralDual ({0} : Keys)),
    ∃ a b c d e z, FiveJet u v P N a b c d e z

variable {q : C22ProjectiveRoot} {U V : Shore}

theorem chamber_four (h : (U,V) ∈ live q) (m : majority U = 4) :
    ∃ (s k : F) (i : Fin 5) (t : Bool) (M P N : Keys),
      U = facing (arcs s (fourRay i) M) (shorter s (fourRay i)) t ∧
      V = pack (arcs k (fourRay i)⁻¹ P) (arcs k (fourRay i)⁻¹ N) ∧
      M.card = 4 ∧ Cubic.tripleAt 0 P ∧ Cubic.tripleAt 0 N ∧ P ≠ N ∧ H4 M P N := by
  obtain ⟨R,L,t,A,B,he,hr,hl,hv,g⟩ := orient_four h m
  obtain ⟨s,i,rfl⟩ := pair_index hl
  obtain ⟨k,hp,hn,hd⟩ := Cubic.column_mem.mp hv
  have e := four_ray_ne i
  have w := move s k e g
  rw [peel_short s e] at w
  have p := zero_sum hp e
  have n := zero_sum hn e
  have r := (peel_size s e R).trans hr
  refine ⟨s,k,i,t,peel s (fourRay i) R,tone k (fourRay i) (keys V 0),
    tone k (fourRay i) (keys V 1),?_,?_,r,p,n,?_,?_⟩
  · rw [undo s e,he]
  · rw [untone k e,untone k e,pack_keys]
  · intro hy
    have hh := congrArg (arcs k (fourRay i)⁻¹) hy
    rw [untone k e,untone k e] at hh
    exact hd hh
  · intro u v
    exact four_lift u v r (by decide) p.1.ge (by rw [n.1]; decide) w

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
