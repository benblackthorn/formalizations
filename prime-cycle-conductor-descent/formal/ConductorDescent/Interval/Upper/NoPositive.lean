module

import ConductorDescent.Interval.Upper.TripleLimit
public import ConductorDescent.Interval.Upper.WideRange
import ConductorDescent.Interval.AtomSizes
import ConductorDescent.Interval.Upper.SmallLengths

/-!
# Excluding two positive triples of the same uniform length

At length eleven there would be a charge of at least 48 and
room for 36. At thirteen the corresponding counts are 32 and 24.
-/

public section

namespace ConductorDescent.Interval.Upper

open Boundary Further.Range Assembly

universe u

variable {k p r q h j : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
  {X Y : Multiset ℂ}

variable [Group G]

theorem no_positive (b : Bounds k p G) (pair : (A, B) ∈ legendrePairs k G)
    (odd : Odd (Fintype.card G + 1)) (rp : r.Prime) (rd : r ∣ k)
    (plus : Plus k r A) (other : Plus k r B)
    (len : Fintype.card G = 3 * r + 1) (high : r < 17) : False := by
  obtain ⟨l⟩ := blocks b.hk rp plus len
  obtain ⟨v⟩ := blocks b.hk rp other len
  have cases_at := fun {t : G} (ne : t ≠ 1) =>
    positive_lag_options b pair rp rd plus other odd len high ne
  have low := b.lo.trans (b.low rp rd)
  rcases Atom.orders rp low high.le with rfl | rfl | rfl
  · refine (show ¬ (13 - 1 : ℕ) * (2 * 2) ≤ 2 * 12 + 12 by decide)
      (triple_limit (q := 13) b.hk.ne_zero pair.1 pair.2.1 rp (by decide)
        (by decide) (by decide) (by decide) (by decide) len l v ?_)
    intro t ne
    obtain ⟨q, Y, Z, i, j, _, _, cut, u, w, _, zj, opt⟩ := cases_at ne
    obtain ⟨rfl, rfl⟩ : q = 13 ∧ j = 2 := by omega
    exact ⟨Y, Z, cut, u, w, zj⟩
  · refine (show ¬ (17 - 1 : ℕ) * (2 * 1) ≤ 1 * 12 + 12 by decide)
      (triple_limit (q := 17) b.hk.ne_zero pair.1 pair.2.1 rp (by decide)
        (by decide) (by decide) (by decide) (by decide) len l v ?_)
    intro t ne
    obtain ⟨q, Y, Z, i, j, _, _, cut, u, w, _, zj, opt⟩ := cases_at ne
    obtain ⟨rfl, rfl⟩ : q = 17 ∧ j = 1 := by omega
    exact ⟨Y, Z, cut, u, w, zj⟩
  omega

theorem common_of_regular (b : Bounds k p G) (pair : (A, B) ∈ legendrePairs k G)
    (odd : Odd (Fintype.card G + 1)) (first : Regular k A) (second : Regular k B)
    (sa : rowSum A = -1 ∨ rowSum A = 1) (sb : rowSum B = -1 ∨ rowSum B = 1) :
    Agreed k A B :=
  regular_signs b pair odd first second (fun _ => no_positive b pair odd) sa sb

end ConductorDescent.Interval.Upper
