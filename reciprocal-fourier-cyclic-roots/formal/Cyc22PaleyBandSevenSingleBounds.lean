module

public import Cyc22PaleyBandSevenSingleForced

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace Single

open SevenField

namespace Factor

/-- Only p is free. The count of scalar input combinations is 4·11,
including p=0. No root, site, mask, or choice of coefficient q or r
is quantified in the four finite checks. -/
abbrev ScalarStop (A B C : F) : Prop :=
  ∀ p : F, p ≠ 0 →
    ¬ (twoTrace A B C p (8*A) (forced A B C p) = 0 ∧
      DividesCoform A B C p (8*A) (forced A B C p))

private theorem straight : ScalarStop 3 0 4 := by decide
private theorem gap : ScalarStop 6 0 4 := by decide
private theorem fifth : ScalarStop 4 5 0 := by decide
private theorem sixth : ScalarStop 2 2 6 := by decide

theorem scalar_stop {A B C : F} (h : Signature A B C) : ScalarStop A B C := by
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact straight
  · exact gap
  · exact fifth
  · exact sixth

theorem block {A B C : F} {N : Keys} (hs : Signature A B C)
    (m : N.card = 2 ∨ N.card = 3) (hn : ∀ x ∈ N, weight A B C x ≠ 0)
    (h₀ : mu A B C N 0 = 0) (h₂ : mu A B C N 2 = 0) :
    2*mu A B C N 3 + 5*A*mu A B C N 1 ≠ 0 := by
  rcases m with h|h
  · exact pair_block hs h hn h₀ h₂
  intro h₃
  obtain ⟨p,r,hz,ht,hd⟩ := forced_pair_sum hs h hn h₀ h₂ h₃
  obtain ⟨hp,hr⟩ := unique_product hs hz
  rw [hr] at ht hd
  exact scalar_stop hs p hp ⟨ht,hd⟩

open SixField

theorem two_forms {A B C : F} {N : Keys} (hs : Signature A B C)
    (m : N.card = 2 ∨ N.card = 3) (hn : ∀ x ∈ N, weight A B C x ≠ 0)
    (h₀ : mu A B C N 0 = 0) {r : Five} (hc : r.keys.card = 5) (hz : 0 ∉ r.keys)
    (h : JetCut r A (mu A B C N 1) (mu A B C N 2) (mu A B C N 3)) :
    (r.sym1 id = 0 ∧ (r.sym5 id)^2 = 1 ∧
      ∀ x : F, x ∈ r.keys ↔ x^5 = r.sym5 id) ∨
    (mu A B C N 1 = 0 ∧ r.sym1 id ≠ 0 ∧
      r.keysᶜ = fan.image (fun x => r.sym1 id * x)) :=
  dichotomy hc hz h (live m hn h₀) (block hs m hn h₀)

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
