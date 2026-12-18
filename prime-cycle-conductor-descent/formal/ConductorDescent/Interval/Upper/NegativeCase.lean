module

public import ConductorDescent.Interval.Upper.LagLimits

/-!
# More thirteen-cycles than can be supplied at order thirty-six
-/

public section

namespace ConductorDescent.Interval.Upper

open Boundary Further.Range

universe u

variable {k p r q h j : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
  {X Y : Multiset ℂ}

open Finset
open scoped Classical

variable {z : ℂ}
  {w : Triple k A} {v : Triple k B}

open SmallNorm

variable {m : ℕ} {D S T : Finset ℂ}

variable [Group G]

theorem negative_case (b : Bounds k 11 G) (pair : (A, B) ∈ legendrePairs k G)
    (n : Fintype.card G = 36) (first : w.TwoPrimes) (last : v.TwoPrimes)
    (neg : w.e = 1) (a : IsRow 143 A) (c : IsRow 143 B) (h : Counts k 4 A B) : False := by
  let D := fixed (w.axis 13) (v.axis 13)
  obtain ⟨S, spareS, size⟩ := spare (by decide : Nat.Prime 11) D
  have x := (Triple.at_36 first n).2
  have y := (Triple.at_36 last n).2
  have i : (w.axis 13).card ≤ 2 := (w.axis_size 13).trans (by omega)
  have high := upper_13 b pair n first last neg a c h spareS
  have bound := w.total_incident 13 S
  have left (z) (hz : z ∈ S) := Triple.minus_links b.odd.pos n first
    (w.all_tags first a) neg (spareS z hz).1 (spareS.ne fixed_one hz) (spareS.left hz)
  rcases v.mark with pos | other
  · have few : D.card ≤ 3 :=
      fixed_card i ((v.axis_size 13).trans (by omega : (v.indices 13).card ≤ 1))
    have each (z) (hz : z ∈ S) :
        161 ≤ (links 13 z (rowBag A) (rowBag A) + links 13 z (rowBag B) (rowBag B)) +
          13 * w.incident 13 z := by
      have := left z hz
      have := Triple.plus_links b.odd.pos n last (v.all_tags last c) pos
        (spareS z hz).1 (spareS.ne fixed_one hz) (spareS.right hz)
      omega
    have low := sum_le_sum each
    rw [sum_const, smul_eq_mul, sum_add_distrib, ← mul_sum] at low
    omega
  have few : D.card ≤ 5 :=
    fixed_card i ((v.axis_size 13).trans (by omega : (v.indices 13).card ≤ 2))
  have each (z) (hz : z ∈ S) :
      (links 13 z (rowBag A) (rowBag A) + links 13 z (rowBag B) (rowBag B)) +
        13 * w.incident 13 z + 13 * v.incident 13 z = 122 := by
    have := left z hz
    have := Triple.minus_links b.odd.pos n last (v.all_tags last c) other
      (spareS z hz).1 (spareS.ne fixed_one hz) (spareS.right hz)
    omega
  have count := sum_congr rfl each
  rw [sum_const, smul_eq_mul, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum] at count
  have := v.total_incident 13 S
  omega

end ConductorDescent.Interval.Upper
