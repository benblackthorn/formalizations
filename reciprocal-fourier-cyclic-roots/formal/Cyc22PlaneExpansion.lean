module

public import Cyc22PlaneCorners

/-! Expand the indicator on the full field before removing the three border terms. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

/-- The only undetermined moment after the two labelled pair identities. -/
@[expose] def skew (a b c : F) : ℤ :=
  ∑ x : F, tone (x - a) * tone (x - b) * tone (x - c)

/-- Remaining count after removing the three distinguished labels. -/
@[expose] def interior (a b c : F) (e : Point) : ℕ :=
  mass ({a, b, c} : Keys)ᶜ (viewAt a b c) e

theorem all_weight {a b c : F} (h : Separated a b c) (e : Point) :
    (∑ x : F, weight e (viewAt a b c x)) =
    11 - e.first * e.second - e.first * e.third - e.second * e.third +
      e.first * e.second * e.third * skew a b c := by
  calc
    _ = ∑ x : F, ((1 : ℤ) + e.first * tone (x - a) + e.second * tone (x - b) +
        e.third * tone (x - c) + e.first * e.second * (tone (x - a) * tone (x - b)) +
        e.first * e.third * (tone (x - a) * tone (x - c)) +
        e.second * e.third * (tone (x - b) * tone (x - c)) +
        e.first * e.second * e.third * (tone (x - a) * tone (x - b) * tone (x - c))) := by
      apply Finset.sum_congr rfl
      intro x _
      simp only [weight, viewAt]
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, line_sum, pair_sum h.1,
        pair_sum h.2.1, pair_sum h.2.2, Finset.sum_const, Finset.card_univ,
        ZMod.card, nsmul_eq_mul, skew]
      ring

theorem outer_weight {a b c : F} (h : Separated a b c) {e : Point} (he : Cube e) :
    weight e (viewAt a b c a) + (weight e (viewAt a b c b) + weight e (viewAt a b c c)) +
      8 * (interior a b c e : ℤ) =
    11 - e.first * e.second - e.first * e.third - e.second * e.third +
      e.first * e.second * e.third * skew a b c := by
  have ha : a ∉ ({b, c} : Keys) := by simp [h.1, h.2.1]
  have hb : b ∉ ({c} : Keys) := by simp [h.2.2]
  have u := Finset.sum_add_sum_compl ({a, b, c} : Keys)
    (fun x => weight e (viewAt a b c x))
  rw [Finset.sum_insert ha, Finset.sum_insert hb, Finset.sum_singleton,
    count_weight (v := viewAt a b c) (s := ({a, b, c} : Keys)ᶜ)
      (fun _ hx => inside_cube hx) he, all_weight h] at u
  exact u

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane
