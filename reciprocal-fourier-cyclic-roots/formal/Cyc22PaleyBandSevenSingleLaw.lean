module

import Cyc22IntegralDual
public import Cyc22PaleyBandSevenSingleFirst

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

open SixField

variable {q : C22ProjectiveRoot} {H N : Keys} {A B C : F} {p : Five}

/-- The omitted-column quartic and the five physical rows determine
these necessary equations. No predicate about a successful pivot,
an upper rank or an external moment table is supplied. -/
theorem circuit_cut (hc : p.keys.card = 5) (hh : H.card = 4) (c : Circuit q p.keys H N)
    (hw : ∀ x ∈ H, weight A B C x = 0) :
    mu A B C N 0 = 0 ∧ JetCut p A (mu A B C N 1) (mu A B C N 2) (mu A B C N 3) := by
  obtain ⟨u⟩ := integral_dual p.keys
  obtain ⟨b,v,P⟩ := recover_packet hc hh c u
  exact ⟨P.mass hw,P.cut hw⟩

theorem circuit_forms (hc : p.keys.card = 5) (hz : 0 ∉ p.keys)
    (hh : H.card = 4) (c : Circuit q p.keys H N)
    (hw : ∀ x ∈ H, weight A B C x = 0) (hs : Signature A B C)
    (m : N.card = 2 ∨ N.card = 3) (hn : ∀ x ∈ N, weight A B C x ≠ 0) :
    mu A B C N 0 = 0 ∧
    ((p.sym1 id = 0 ∧ (p.sym5 id)^2 = 1 ∧
      ∀ x : F, x ∈ p.keys ↔ x^5 = p.sym5 id) ∨
    (mu A B C N 1 = 0 ∧ p.sym1 id ≠ 0 ∧
      p.keysᶜ = fan.image (fun x => p.sym1 id * x))) := by
  obtain ⟨h₀,cut⟩ := circuit_cut hc hh c hw
  exact ⟨h₀,two_forms hs m hn h₀ hc hz cut⟩

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
