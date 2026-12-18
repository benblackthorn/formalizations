module

public import ConductorDescent.Interval.Upper.AgreementBounds
import ConductorDescent.Interval.ShortRows

/-!
# The companion of a mixed row at order thirty-four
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

namespace Triple

theorem uniform_34 (two : w.TwoPrimes) (n : Fintype.card G = 34) :
    w.e = 0 ↔ w.q = w.r ∧ w.r = w.s := by
  obtain ⟨l, r, s⟩ := widths two
  have := w.length
  have := w.mark
  omega

theorem small_axis (two : w.TwoPrimes) (n : Fintype.card G = 34) :
    (w.axis 13).card ≤ 1 :=
  (w.axis_size 13).trans (by rw [(at_34 two n).2]; have := w.mark; omega)

end Triple

theorem base_terms (sub : X ≤ Y) {D : Finset ℂ}
    (size : D.card ≤ 1) (one : 1 ∈ D) (zero : outside 13 D X = 0) :
    X.card ≤ powerCount 13 1 Y := by
  have mem : ∀ z ∈ X.map (· ^ 13), z ∈ D := by
    intro z hz
    by_contra h
    have hit : z ∈ (X.map (· ^ 13)).filter (· ∉ D) := Multiset.mem_filter.mpr ⟨hz, h⟩
    exact (Multiset.card_pos_iff_exists_mem.mpr ⟨z, hit⟩).ne' zero
  have count : (X.map (· ^ 13)).count 1 = (X.map (· ^ 13)).card :=
    Multiset.count_eq_card.mpr fun z hz => card_le_one.mp size 1 one z (mem z hz)
  rw [Multiset.card_map] at count
  exact count.symm.trans_le (Multiset.count_le_of_le 1 (Multiset.map_le_map sub))

variable [Group G]

theorem partner (b : Bounds k 11 G) (pair : (A, B) ∈ legendrePairs k G)
    (n : Fintype.card G = 34) (first : w.TwoPrimes) (last : v.TwoPrimes)
    (h : Counts k 2 A B) (mixed : ¬ (w.q = w.r ∧ w.r = w.s)) : v.Aligned := by
  have left := Triple.at_34 first n
  have right := Triple.at_34 last n
  have mark : w.e = 1 := by
    have := w.mark
    have ne := mt (Triple.uniform_34 first n).mp mixed
    omega
  by_cases other : ¬ (v.q = v.r ∧ v.r = v.s)
  · exact mixed_aligned b (swap_pair pair) last first h.swap other
  have pos := (Triple.uniform_34 last n).mpr (not_not.mp other)
  by_contra bad
  obtain ⟨T, ret, size⟩ := Triple.unaligned bad
  have bound := fixed_card ((w.axis_size 11).trans (by omega : (w.indices 11).card ≤ 2)) size
  change (fixed (w.axis 11) T).card ≤ 5 at bound
  have l := w.mixed_size
  have r := v.mixed_size
  rw [left.1, left.2, mark] at l
  rw [right.1, right.2, pos] at r
  have each (t : G) (nt : t ∈ univ.erase 1) :
      26 ≤ powerCount 13 1 (rowBag (correctedList A B t)) := by
    obtain ⟨S, X, eq, _, cyc, _, len⟩ := h t (mem_erase.mp nt).1
    have sub : X ≤ rowBag (correctedList A B t) := eq.symm ▸ le_add_self
    have letters := thirteen_inside b pair n first last sub cyc
    obtain ⟨i, tot, num⟩ := off_capacity (j := 4) b pair first last w.retained ret sub cyc
      letters (by omega)
    have small := fixed_card (Triple.small_axis first n) (Triple.small_axis last n)
    exact len.symm.trans_le (base_terms sub small fixed_one (by omega))
  have le := (sum_le_sum each).trans (agreement_budget b pair n first last)
  rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, n, smul_eq_mul] at le
  omega

end ConductorDescent.Interval.Upper
