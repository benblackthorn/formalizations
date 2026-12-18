module

public import ConductorDescent.Interval.Upper.TripleRow

/-!
# The three directed rectangles in a triple
-/

public section

namespace ConductorDescent.Interval.Upper

open Boundary Further.Range Assembly

universe u

variable {k p r q h j : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
  {X Y : Multiset ℂ}

/-- Each inequality is strict because a crossing of value one
occupies a cycle as well. -/
@[expose]
def Cuts (n q r s e : ℕ) : Prop :=
  (q = r ∨ (q - e - 1) * (r - 1) < 4 * (n - 1)) ∧
  (q = s ∨ (q - e - 1) * (s - 1) < 4 * (n - 1)) ∧
  (r = s ∨ (r - 1) * (s - 1) < 4 * (n - 1))

theorem Triple.cuts [Group G] (b : Bounds k p G) (row : IsRow k A)
    (lim : AtMost k 6 A B) (w : Triple k A) : Cuts (Fintype.card G) w.q w.r w.s w.e := by
  have ql := b.low w.qp w.qd
  have rl := b.low w.rp w.rd
  have sl := b.low w.sp w.sd
  have lo := b.lo
  have mark := w.mark
  obtain ⟨part, sz⟩ := w.first
  have len : w.X.card = w.q - w.e := by omega
  have h := w.blocks
  refine ⟨or_iff_not_imp_left.mpr fun diff => ?_, or_iff_not_imp_left.mpr fun diff => ?_,
    or_iff_not_imp_left.mpr fun diff => ?_⟩
  · have cap := crossing_budget b row lim w.qp w.rp diff w.ha w.hc
      ((add_le_add_right le_self_add w.X).trans h) part le_rfl (by omega)
      (by rw [card_cycleBag]; omega)
    rw [len, card_cycleBag] at cap
    omega
  · have cap := crossing_budget b row lim w.qp w.sp diff w.ha w.hd
      ((add_le_add_right le_add_self w.X).trans h) part le_rfl (by omega)
      (by rw [card_cycleBag]; omega)
    rw [len, card_cycleBag] at cap
    omega
  have cap := crossing_budget b row lim w.rp w.sp diff w.hc w.hd
    (le_add_self.trans h) le_rfl le_rfl (by rw [card_cycleBag]; omega)
    (by rw [card_cycleBag]; omega)
  rw [card_cycleBag, card_cycleBag] at cap
  omega

private theorem small_pair {n e : ℕ} (lo : 11 ≤ p) (lt : n + 1 < 4 * p)
    (l : p ≤ q) (h : p ≤ r) (bit : e ≤ 1)
    (cut : (q - e - 1) * (r - 1) < 4 * (n - 1)) : q ≤ 19 ∧ r ≤ 19 := by
  constructor
  · by_contra! high
    have := Nat.mul_le_mul (show 18 ≤ q - e - 1 by omega) (show p - 1 ≤ r - 1 by omega)
    omega
  by_contra! high
  have := Nat.mul_le_mul (show p - 2 ≤ q - e - 1 by omega) (show 19 ≤ r - 1 by omega)
  omega

theorem Cuts.small {n s e : ℕ} (lo : 11 ≤ p) (lt : n + 1 < 4 * p)
    (l : p ≤ q) (h : p ≤ r) (t : p ≤ s) (bit : e ≤ 1) (c : Cuts n q r s e)
    (diff : ¬ (q = r ∧ r = s)) : q ≤ 19 ∧ r ≤ 19 ∧ s ≤ 19 := by
  obtain ⟨a, b, _⟩ := c
  rcases a with eq | ca <;> rcases b with same | cb
  · exact (diff ⟨eq, eq.symm.trans same⟩).elim
  · have := small_pair lo lt l t bit cb
    omega
  · have := small_pair lo lt l h bit ca
    omega
  exact ⟨(small_pair lo lt l h bit ca).1, (small_pair lo lt l h bit ca).2,
    (small_pair lo lt l t bit cb).2⟩

end ConductorDescent.Interval.Upper
