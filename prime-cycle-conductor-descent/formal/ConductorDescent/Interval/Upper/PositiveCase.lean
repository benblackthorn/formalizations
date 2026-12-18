module

public import ConductorDescent.Interval.Upper.LagLimits

/-!
# Too few eleven-cycles at order thirty-six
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

theorem positive_case (hk : 0 < k) (n : Fintype.card G = 36)
    (first : w.TwoPrimes) (last : v.TwoPrimes) (pos : w.e = 0) (pos' : v.e = 0)
    (a : IsRow 143 A) (c : IsRow 143 B) (h : Counts k 4 A B) : False := by
  let D := fixed (w.axis 11) (v.axis 11)
  obtain ⟨S, spareS, size⟩ := spare (by decide : Nat.Prime 13) D
  have x := (Triple.at_36 first n).1
  have y := (Triple.at_36 last n).1
  have few : D.card ≤ 5 :=
    fixed_card ((w.axis_size 11).trans (by omega : (w.indices 11).card ≤ 2))
      ((v.axis_size 11).trans (by omega : (v.indices 11).card ≤ 2))
  have low := lower_11 hk n a c h spareS
  have each (z) (hz : z ∈ S) :
      links 11 z (rowBag A) (rowBag A) + links 11 z (rowBag B) (rowBag B) =
        118 + 11 * w.incident 11 z + 11 * v.incident 11 z := by
    have := Triple.short_links hk n first (w.all_tags first a) pos
      (spareS z hz).1 (spareS.ne fixed_one hz) (spareS.left hz)
    have := Triple.short_links hk n last (v.all_tags last c) pos'
      (spareS z hz).1 (spareS.ne fixed_one hz) (spareS.right hz)
    omega
  have count := sum_congr rfl each
  rw [sum_add_distrib] at low
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_const,
    smul_eq_mul, ← mul_sum, ← mul_sum] at count
  have := w.total_incident 11 S
  have := v.total_incident 11 S
  omega

end ConductorDescent.Interval.Upper
