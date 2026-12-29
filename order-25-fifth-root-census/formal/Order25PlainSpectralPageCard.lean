module

public import Order25PlainSpectralPage
import Order25PlainStripMoments
import Order25FifthProfileQuot
import Mathlib.SetTheory.Cardinal.Finite

/-! Count the sparse spectral classes in the constant-profile quotient. -/

public section
noncomputable section

namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity

open General (letter basic)
open LegendrePairs.Order25.FifthCensus.ProfileData (plain Phases page page_iff)

/-- Constant-profile phases modulo the gauge that realize the primary Fourier polynomial. -/
abbrev PlainSpectralGaugePage :=
  {q : Phases plain // ∃ T : PhaseTable,
    q = page plain (axes T) ∧
      (angular phase (letter basic T) 1).charpoly = fourier}

/-- The gauge class of the sparse phase with the given three coefficients. -/
def sparseSpectralPage (p : F × F × F) : PlainSpectralGaugePage :=
  ⟨page plain (axes (sparse p.1 p.2.1 p.2.2)),
    ⟨sparse p.1 p.2.1 p.2.2,rfl,at_sparse p.1 p.2.1 p.2.2⟩⟩

theorem sparseSpectralPage_injective : Function.Injective sparseSpectralPage := by
  intro p q e
  rcases p with ⟨a,b,c⟩
  rcases q with ⟨A,B,C⟩
  have eq := congrArg Subtype.val e
  change page plain (axes (sparse a b c)) = page plain (axes (sparse A B C)) at eq
  obtain ⟨ea,eb,ec⟩ := (strip_sparse_iff a b c A B C).mp ((page_iff plain _ _).mp eq)
  exact Prod.ext ea (Prod.ext eb ec)

theorem sparseSpectralPage_surjective : Function.Surjective sparseSpectralPage := by
  intro q
  obtain ⟨T,hq,hT⟩ := q.property
  obtain ⟨p,hp,_⟩ := (plain_spectral_iff_unique_sparse_page T).mp hT
  refine ⟨p,Subtype.ext ?_⟩
  change page plain (axes (sparse p.1 p.2.1 p.2.2)) = q.val
  exact hp.trans hq.symm

/-- The sparse coefficients parametrize all 125 Fourier spectrum phase classes bijectively. -/
def plainSpectralGaugeEquiv : (F × F × F) ≃ PlainSpectralGaugePage :=
  Equiv.ofBijective sparseSpectralPage
    ⟨sparseSpectralPage_injective,sparseSpectralPage_surjective⟩

theorem plain_spectral_gauge_card : Nat.card PlainSpectralGaugePage = 125 := by
  have hF : Nat.card F = 5 := by rw [Nat.card_eq_fintype_card,ZMod.card]
  simp only [Nat.card_congr plainSpectralGaugeEquiv.symm,Nat.card_prod,hF]

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity

end
