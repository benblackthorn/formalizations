module

public import Cyc22PaleyBandSixUpperRecFour
public import Cyc22PaleyBandSixUpperRecFive
public import Cyc22PaleyBandSixUpperRecShort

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

/-- Four-row and two-row recurrences with signed levels through six. -/
structure FourLaw (P N : Keys) (m a b c : F) (f g : Tape) : Prop where
  x : FourRule f m a b c
  y : TwoRule g
  eqs : Levels P N 6 f g

/-- Five-row and singleton recurrences with signed evaluation constraints. -/
structure FiveLaw (P N : Keys) (m a b c d : F) (f g : Tape) : Prop where
  x : FiveRule f m a b c d
  y : OneRule g
  eqs : Levels P N 5 f g

variable {M P N : Keys} {m a b c d : F}

/-- Grade 6 on a four-row and two-row block.
No finite-field solution is lifted in the opposite direction. -/
theorem six_steps (hm : M.card = 4) (h : H4 M P N) (x : Quartic M m a b c) :
    ∃ f g, FourLaw P N m a b c f g := by
  obtain ⟨⟨u,v⟩⟩ := dual_pair M ({1,-1} : Keys)
  obtain ⟨w,r,hw,s⟩ := four_series hm h u v
  exact ⟨pick u w,pick v r,rule_four u w hm hw x,rule_two v r,
    signed_levels s (h := 6) (by omega) (by decide) (by decide)⟩

/-- Grade 5 for both five-row strata. -/
theorem five_steps (hm : M.card = 5) (h : H5 M P N) (x : Quintic M m a b c d) :
    ∃ f g, FiveLaw P N m a b c d f g := by
  obtain ⟨⟨u,v⟩⟩ := dual_pair M ({0} : Keys)
  obtain ⟨w,r,hw,s⟩ := five_series hm h u v
  exact ⟨pick u w,pick v r,rule_five u w hm x,rule_one v r hw,
    signed_levels s (h := 5) (by omega) (by decide) (by decide)⟩

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
