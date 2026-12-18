module

public import ConductorDescent.Interval.StrictLag
import ConductorDescent.Interval.TimeBands

/-!
# One outside prime in a short lag

A bounded cover controls the full support by adding at most
one new label per exception. Two different projected cycles
of prime lengths at least eleven cannot both fit on seventeen
labels.
-/

public section

namespace ConductorDescent.Interval.Strict

universe u v

open Boundary Finset Time
open scoped Classical

variable {k q r m c e : ℕ} {X : Multiset ℂ} {L : List ℕ}

theorem Cover.image (h : Cover m c e X) : (powerImage m X).card ≤ c + e := by
  obtain ⟨D, d, size⟩ := h
  let F := powerImage m X \ D
  have split := mass_le m (D ∪ F) X
  have dis : Disjoint D F := disjoint_left.mpr (fun _ a b => (mem_sdiff.mp b).2 a)
  rw [mass, sum_union dis] at split
  change mass m D X + mass m F X ≤ X.card at split
  have low : F.card ≤ mass m F X := by
    rw [mass, ← mul_one F.card, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun z hz => Multiset.count_pos.mpr
      (Multiset.mem_toFinset.mp (mem_sdiff.mp hz).1)
  have sub : powerImage m X ⊆ D ∪ F := fun z hz => mem_union.mpr (by
    by_cases inD : z ∈ D
    · exact .inl inD
    exact .inr (mem_sdiff.mpr ⟨hz, inD⟩))
  exact (card_le_card sub).trans ((card_union_le D F).trans (by omega))

theorem Cover.outside (h : Cover m c e X) (hk : k ≠ 0) (least : 7 = k.minFac)
    (dv : 7 ∣ m) (small : c + e ≤ 17) (pack : Packing k X L)
    (mem : q ∈ L) (miss : ¬ q ∣ m) (mem' : r ∈ L) (miss' : ¬ r ∣ m) : q = r := by
  by_contra diff
  have all : ∀ z ∈ X, z ^ m ∈ powerImage m X := fun z hz =>
    Multiset.mem_toFinset.mpr (Multiset.mem_map_of_mem _ hz)
  obtain ⟨S, left⟩ := pack.band hk mem miss all
  obtain ⟨T, right⟩ := pack.band hk mem' miss' all
  obtain ⟨qp, qd, _⟩ := pack.part mem
  obtain ⟨rp, rd, _⟩ := pack.part mem'
  have := left.room right qp rp diff
  have := h.image
  have := (next least qp qd).resolve_left (by rintro rfl; exact miss dv)
  have := (next least rp rd).resolve_left (by rintro rfl; exact miss' dv)
  omega

end ConductorDescent.Interval.Strict
