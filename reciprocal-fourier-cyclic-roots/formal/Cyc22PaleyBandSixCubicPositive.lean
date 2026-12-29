module

public import Cyc22PaleyBandSixCubicRows
import Mathlib.Data.Finset.Card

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

namespace Cubic

variable {k : F} {P N : Keys}

theorem stats (hp : tripleAt k P) (hn : tripleAt k N) (hd : P ≠ N) :
    (pack P N).card = 6 ∧ majority (pack P N) = 3 ∧ doubles (pack P N) ≤ 1 := by
  have h := facing_stats P N false
  rw [hp.1,hn.1] at h
  exact ⟨h.1,h.2.1,h.2.2.le.trans (shared hp hn hd)⟩

theorem positive (q : C22ProjectiveRoot) (r : ColLabel)
    (hp : tripleAt k P) (hn : tripleAt k N) (hd : P ≠ N) :
    (row r,pack P N) ∈ live q := by
  obtain ⟨hu,ha⟩ := row_stats r
  obtain ⟨hv,hc,he⟩ := stats hp hn hd
  refine Finset.mem_filter.mpr ⟨mem_shape.mpr ⟨hu,hv⟩,?_,?_⟩
  · change doubles (pack P N) < bandMinority (row r) ∧
      bandMinority (row r) < bandMinority (pack P N)
    have h := (split_numbers (row r)).1
    have g := (split_numbers (pack P N)).1
    omega
  · obtain ⟨s,i,b⟩ := r
    obtain ⟨_,_,w⟩ := signal q s i hp hn
    exact signed_positive w b false

end Cubic

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
