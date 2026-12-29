module

public import Order25SpectrumCubic
import Order25FifthProfileQuot
import Order25GapPairOrdinaryAngular
import Order25PlainStripMoments

/-! Characterize the spectral condition for a constant profile by a unique sparse
representative. -/

public section
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity

open General (letter basic)
open General.UniformCase (moment)
open LegendrePairs.Order25.FifthCensus.ProfileData (plain page strip page_iff)

/-- The original plain offset table has the Fourier spectrum precisely when
its strip page has a unique sparse coordinate triple. -/
theorem plain_spectral_iff_unique_sparse_page (T : PhaseTable) :
    (angular phase (letter basic T) 1).charpoly = fourier ↔
      ∃! p : F × F × F,
        page plain (axes (sparse p.1 p.2.1 p.2.2)) = page plain (axes T) := by
  constructor
  · intro h
    let a := moment T (fun s k => s^2*k^2)
    let b := moment T (fun s k => s*k^2)
    let c := moment T (fun s k => s^2*k)
    have hstrip : strip plain (axes (sparse a b c)) (axes T) :=
      residual (detect (fun s p => no_charge h s p))
    have hpage : page plain (axes (sparse a b c)) = page plain (axes T) :=
      (page_iff _ _ _).mpr hstrip
    refine ⟨(a,b,c), hpage, ?_⟩
    rintro ⟨a',b',c'⟩ h'
    have hs : strip plain (axes (sparse a' b' c')) (axes (sparse a b c)) :=
      (page_iff _ _ _).mp (h'.trans hpage.symm)
    obtain ⟨ha,hb,hc⟩ := (strip_sparse_iff a' b' c' a b c).mp hs
    exact Prod.ext ha (Prod.ext hb hc)
  · rintro ⟨⟨a,b,c⟩, hpage, _⟩
    have hs : strip plain (axes (sparse a b c)) (axes T) :=
      (page_iff _ _ _).mp hpage
    have hcmp : Compare (abc a b c) (letter basic T) := by
      apply affine 1 1 0 0 (by decide) (by decide)
      simpa only [one_mul,add_zero,axes] using! hs
    exact (compare_angular hcmp 1).symm.trans (at_sparse a b c)

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity
end
