module

public import ConductorDescent.Interval.TimeBands
import ConductorDescent.Interval.TimeBins
import ConductorDescent.Interval.TimeWeights

/-!
# One outside prime after the ninety-first power

In a packing of length fifty-six with least prime seven, a thirteen
forces another length outside seven and thirteen. At most nineteen
labels allow only one such prime and one projected image. The outside
length occurs twice for eleven and once for seventeen.
-/

public section

namespace ConductorDescent.Interval.Time

universe u v

open Boundary Finset
open scoped Classical

variable {k q : ℕ} {X : Multiset ℂ} {L : List ℕ} {S T : Finset ℂ} {c : ℂ}

private theorem outside (qp : q.Prime) (lo : 11 ≤ q) (ne : q ≠ 13) : ¬ q ∣ 91 := by
  intro dv
  rcases qp.dvd_mul.mp (show q ∣ 7 * 13 from dv) with a | a
  · have := Nat.le_of_dvd (by decide : 0 < 7) a
    omega
  exact ne ((Nat.prime_dvd_prime_iff_eq qp (by decide)).mp a)

theorem Packing.find_outside (h : Packing k X L) (hk : 0 < k) (least : 7 = k.minFac)
    (size : L.sum = 56) (hit : 13 ∈ L) (all : ∀ z ∈ X, z ^ 91 ∈ S) :
    ∃ q, q.Prime ∧ 11 ≤ q ∧ q ≠ 13 ∧ ∃ T, Band S q T := by
  obtain ⟨q, mem, ne, diff⟩ := h.another least size hit (by decide)
  obtain ⟨qp, dv, _⟩ := h.part mem
  have lo := prime_low least qp dv ne
  exact ⟨q, qp, lo, diff, h.band hk.ne' mem (outside qp lo diff) all⟩

theorem Packing.mixed_count (h : Packing k X L) (hk : 0 < k) (least : 7 = k.minFac)
    (size : L.sum = 56) (hit : 13 ∈ L) (all : ∀ z ∈ X, z ^ 91 ∈ S) (few : S.card ≤ 19)
    (qp : q.Prime) (lo : 11 ≤ q) (ne : q ≠ 13) (line : Band S q T) (mem : c ∈ T) :
    ∃ i j : ℕ, powerCount 91 c X = (if q = 11 then 2 else 1) + 7 * i + 13 * j := by
  have only (r) (hr : r ∈ L) : r = 7 ∨ r = 13 ∨ r = q := by
    by_cases u : r = 7
    · exact .inl u
    by_cases v : r = 13
    · exact .inr (.inl v)
    obtain ⟨rp, dv, _⟩ := h.part hr
    have low := prime_low least rp dv u
    obtain ⟨U, other⟩ := h.band hk.ne' hr (outside rp low v) all
    refine .inr (.inr (by_contra fun diff => ?_))
    have := other.room line rp qp diff
    omega
  have value : L.count q = if q = 11 then 2 else 1 := by
    have := weights qp lo (line.bound.trans few) ne size hit only
    split <;> omega
  rw [← value]
  refine h.bin hk (dvd_refl _) (outside qp lo ne) all ?_
  intro r hr miss U u
  rcases only r hr with rfl | rfl | rfl
  · exact (miss (by decide)).elim
  · exact (miss (by decide)).elim
  rw [u.unique line (by omega)]
  exact iff_of_true mem rfl

end ConductorDescent.Interval.Time
