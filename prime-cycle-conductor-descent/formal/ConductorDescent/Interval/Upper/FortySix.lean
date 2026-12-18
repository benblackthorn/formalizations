module

public import ConductorDescent.Interval.Upper.TripleTable
import ConductorDescent.Interval.ShortRows

/-!
# The last mixed triple at thirteen
-/

public section

namespace ConductorDescent.Interval.Upper

open Boundary Further.Range Assembly

universe u

variable {k p r q h j : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
  {X Y : Multiset ℂ}

open scoped Classical

variable [Group G]

namespace Triple

variable (w : Triple k A)

theorem shape46 (b : Bounds k 13 G) (pair : (A, B) ∈ legendrePairs k G)
    (n : Fintype.card G = 46) : w.q = 13 ∧ w.r = 17 ∧ w.s = 17 ∧ w.e = 1 := by
  have len := w.length
  have bit := w.mark
  have mix : ¬(w.q = w.r ∧ w.r = w.s) := by
    intro same
    have eq : w.q = 15 := by omega
    have bad := w.qp
    rw [eq] at bad
    exact (by decide : ¬ Nat.Prime 15) bad
  have lt : Fintype.card G + 1 < 4 * 13 := by omega
  have opt := alternative b pair.1 lt (by decide) (at_most_six b pair lt) w mix
  exact (opt.resolve_right (fun h => (by decide : (13 : ℕ) ≠ 11) h.1)).2.2

include w in
theorem repeated46 (b : Bounds k 13 G) (pair : (A, B) ∈ legendrePairs k G)
    (n : Fintype.card G = 46) :
    4 ≤ ∑ t ∈ Finset.univ.erase 1, repeats A t := by
  obtain ⟨q, r, s, e⟩ := w.shape46 b pair n
  have lim := at_most_six b pair (by omega)
  have low := w.first.2
  have h := w.blocks
  obtain ⟨z, xz, yz⟩ := common_letter b pair.1 lim w.qp w.rp (by omega) w.ha w.hc
    ((add_le_add_right le_self_add w.X).trans h) w.first.1 le_rfl
    (by rw [card_cycleBag]; omega) (by rw [card_cycleBag]; omega)
    (by rw [card_cycleBag, r]; omega)
  obtain ⟨v, xv, zv⟩ := common_letter b pair.1 lim w.qp w.sp (by omega) w.ha w.hd
    ((add_le_add_right le_add_self w.X).trans h) w.first.1 le_rfl
    (by rw [card_cycleBag]; omega) (by rw [card_cycleBag]; omega)
    (by rw [card_cycleBag, s]; omega)
  have eq := (w.layout.resolve_right (fun j => by have := j.1; omega)).2.2.2
  have bound := four_coincidences xz yz xv zv
  rw [← eq, card_rowBag, ← count_repeats (B := A) b.hk.ne_zero pair.1] at bound
  omega

end Triple

theorem no_forty_six (b : Bounds k 13 G) (pair : (A, B) ∈ legendrePairs k G)
    (n : Fintype.card G = 46) (w : Triple k A) (v : Triple k B) : False := by
  obtain ⟨q, r, _, e⟩ := w.shape46 b pair n
  have marks := v.repeated46 b (swap_pair pair) n
  have len := w.first.2
  have cap := crossing_budget b pair.1 (at_most_six b pair (by omega))
    w.qp w.rp (by omega) w.ha w.hc
    ((add_le_add_right le_self_add w.X).trans w.blocks) w.first.1 le_rfl
    (by omega) (by rw [card_cycleBag]; omega)
  rw [card_cycleBag, r] at cap
  omega

end ConductorDescent.Interval.Upper
