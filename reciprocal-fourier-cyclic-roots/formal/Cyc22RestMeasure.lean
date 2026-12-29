module

public import Cyc22RestLaws
public import Cyc22IntegralRoots

/-! One joint record on the actual transformed row sets. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Seed
open IntegralJet
open Polynomial

attribute [local instance] primeFact

/-- Two digit arrays and recurrence parameters for the measured configuration. -/
structure Measured (a b : F) (U V : Keys) where
  /-- Digit array of the six-site block. -/
  f : Digits
  /-- Digit array of the three-site block. -/
  g : Digits
  /-- Coefficient at lag 1 in the six-site recurrence. -/
  x₁ : F
  /-- Coefficient at lag 2 in the six-site recurrence. -/
  x₂ : F
  /-- Coefficient at lag 3 in the six-site recurrence. -/
  x₃ : F
  /-- Coefficient at lag 4 in the six-site recurrence. -/
  x₄ : F
  /-- Coefficient at lag 5 in the six-site recurrence. -/
  x₅ : F
  /-- Coefficient at lag 6 in the six-site recurrence. -/
  x₆ : F
  /-- Coefficient at lag two in the three-site recurrence. -/
  y₂ : F
  /-- Coefficient at lag three in the three-site recurrence. -/
  y₃ : F
  good : Good a b
  six : U.card = 6
  three : V.card = 3
  signs : Sheets a b f g
  long : LongLaw f x₁ x₂ x₃ x₄ x₅ x₆
  short : ShortLaw g y₂ y₃
  large : ∀ z ∈ U, z^6 = -x₁*z^5-x₂*z^4+(-x₃)*z^3-x₄*z^2+(-x₅)*z-x₆
  small : ∀ z ∈ V, z^3 = 0*z^2-y₂*z+(-y₃)

theorem measure_rows {U V : Keys} {a b : F} {q : C22ProjectiveRoot} {A B : Signal}
    (hu : U.card = 6) (hv : V.card = 3) (hc : IntegralJet.total V = 0)
    (hg : Good a b) (h : ChannelsAt q U V (bright a b) (shadow a b) A B) :
    Nonempty (Measured a b U V) := by
  obtain ⟨u⟩ := integral_dual U
  obtain ⟨v⟩ := integral_dual V
  obtain ⟨f,g,hs⟩ := physical_sheets u v hu hv hg h
  obtain ⟨E,J,hV⟩ := IntegralJet.cubic hv
  obtain ⟨M,N,P,Q,R,hU⟩ := IntegralJet.sextic hu
  have he (z : F) (hz : z ∈ V) : z^3 = 0*z^2-E*z+(-(-J)) := by
    rw [neg_neg,← hc]
    exact (hV z).mp hz
  have hf (z : F) (hz : z ∈ U) :
      z^6 = -(-IntegralJet.total U)*z^5-M*z^4+(-(-N))*z^3-P*z^2+(-(-Q))*z-R := by
    rw [neg_neg,neg_neg,neg_neg]
    exact (hU z).mp hz
  exact ⟨⟨pick u f,pick v g,-IntegralJet.total U,M,-N,P,-Q,R,E,-J,hg,hu,hv,hs,
    derive_long u f hu hf,derive_short v g hv he,hf,he⟩⟩

theorem actual_measures {q : C22ProjectiveRoot} {p : Masks}
    (h : Actual q p) (hb : Balanced p) :
    ∃ U V k c l a b, Layout p U V k c l a b ∧
      Nonempty (Measured a b (copy c l U) (copy c l V)) := by
  obtain ⟨U,V,k,c,l,a,b,A,B,lay,hc⟩ := actual_layout h hb
  exact ⟨U,V,k,c,l,a,b,lay,measure_rows lay.size₁ lay.size₂ lay.centered lay.good hc⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top
