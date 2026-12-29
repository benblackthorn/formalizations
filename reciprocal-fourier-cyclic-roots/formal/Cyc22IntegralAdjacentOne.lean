module

public import Cyc22IntegralThird
public import Cyc22IntegralFourth

/-! Every comparison and the one-double count, conditional only on the CRT decoder. -/

public section

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
namespace IntegralJet

open AdjFold AdjFold.EvenCenter AdjFold.EvenCenter.Upper

variable {p : Masks} {Q : Quad} {f g : Digits} {c : F} {j : Jet}

/-- Eight coefficients extracted from digit levels two through four. -/
@[expose] def extracted (j : Jet) (f g : Digits) : Coefficients :=
  ⟨f 2 6, f 2 5 - j.t * f 2 6,
    f 3 5, f 3 7, g 3 4 / g 0 1, f 4 6, f 4 8, g 4 5 / g 0 1⟩

theorem Dossier.comparisons (h : Dossier p Q j c f g) :
    Comparisons j (extracted j f g) := by
  have a := h.second
  have b := h.third
  have d := h.fourth
  refine ⟨a.sixTop, ?_, a.threeTop, a.threeNext, b.five, b.seven, b.minor,
    b.difference, d.six, d.eight, d.minor, d.difference⟩
  change 30 * (f 2 5 - j.t * f 2 6 + j.t * f 2 6) = -j.t * j.u
  rw [sub_add_cancel]
  exact a.sixNext

theorem coefficients_of_centered (a : Decoder) (q : C22ProjectiveRoot)
    (hp : p ∈ centered q) : HasCoefficients p := by
  obtain ⟨k, R, z, b, f₀, g₀, _, h, e, r⟩ := same_order a q hp
  exact ⟨parityTurn b + k, z, extracted z f₀ g₀, e, h.comparisons, r⟩

theorem single_orbit (a : Decoder) (q : C22ProjectiveRoot) :
    ∀ p ∈ centered q, p ∈ block Seed.seed := by
  intro p hp
  exact reaches_seed q hp (jet_of_coefficients (coefficients_of_centered a q hp))

theorem adjacent_one (a : Decoder) (q : C22ProjectiveRoot) :
    ((repeated q).filter fun p => doubles p.2 = 1).card = 12100 :=
  (Seed.exact_iff_reached q).mpr (single_orbit a q)

end IntegralJet
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
