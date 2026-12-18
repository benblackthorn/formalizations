module

public import ConductorDescent.Interval.Upper.TripleCuts
import Mathlib.Tactic.IntervalCases

/-!
# All unequal triples above seven
-/

public section

namespace ConductorDescent.Interval.Upper

open Boundary Further.Range Assembly

universe u

variable {k p r q h j : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
  {X Y : Multiset ℂ}

/-- For least prime thirteen, a punctured thirteen and two full seventeens.
For least prime eleven, the permitted lengths are eleven and thirteen. -/
@[expose]
def Candidate (p n q r s e : ℕ) : Prop :=
  (p = 13 ∧ n = 46 ∧ q = 13 ∧ r = 17 ∧ s = 17 ∧ e = 1) ∨
  (p = 11 ∧ (q = 11 ∨ q = 13) ∧ (r = 11 ∨ r = 13) ∧ (s = 11 ∨ s = 13) ∧
    ((n = 34 ∧ e = 1) ∨ n = 36 ∨ (n = 38 ∧ e = 0)))

private def primeAt : Fin 4 → ℕ := ![11, 13, 17, 19]

private theorem represented (qp : q.Prime) (l : 11 ≤ q) (h : q ≤ 19) :
    ∃ i, primeAt i = q := by
  have opts : q = 11 ∨ q = 13 ∨ q = 17 ∨ q = 19 := by
    interval_cases q <;> revert qp <;> decide
  rcases opts with rfl | rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  exact ⟨3, rfl⟩

private def test (l n x y z e : ℕ) : Prop :=
  l ≤ x → l ≤ y → l ≤ z → n + 1 < 4 * l →
    ¬(x = y ∧ y = z) → Cuts n x y z e → Candidate l n x y z e

private instance (l n x y z e : ℕ) : Decidable (test l n x y z e) := by
  unfold test Cuts Candidate
  infer_instance

private theorem table : ∀ (p : Fin 2) (a b c : Fin 4) (e : Fin 2),
    let l := 11 + 2 * p.val
    let x := primeAt a
    let y := primeAt b
    let z := primeAt c
    let n := x + y + z + 1 - 2 * e.val
    test l n x y z e.val := by
  decide +kernel

theorem alternative [Group G] (b : Bounds k p G) (row : IsRow k A)
    (lt : Fintype.card G + 1 < 4 * p) (small : p < 17)
    (lim : AtMost k 6 A B) (w : Triple k A) (mix : ¬ (w.q = w.r ∧ w.r = w.s)) :
    Candidate p (Fintype.card G) w.q w.r w.s w.e := by
  have lo := b.lo
  have lp := b.prime
  have opt : p = 11 ∨ p = 13 := by
    interval_cases p <;> revert lp <;> decide
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, 11 + 2 * i.val = p := by
    rcases opt with eq | eq
    · exact ⟨0, eq.symm⟩
    exact ⟨1, eq.symm⟩
  have cut := w.cuts b row lim
  have l := b.low w.qp w.qd
  have h := b.low w.rp w.rd
  have t := b.low w.sp w.sd
  have bit := w.mark
  obtain ⟨xl, yl, zl⟩ := cut.small lo lt l h t (by omega) mix
  obtain ⟨a, ha⟩ := represented w.qp (lo.trans l) xl
  obtain ⟨c, hc⟩ := represented w.rp (lo.trans h) yl
  obtain ⟨d, hd⟩ := represented w.sp (lo.trans t) zl
  have len : w.q + w.r + w.s + 1 - 2 * w.e = Fintype.card G := by
    have := w.length
    omega
  have tests := table i a c d ⟨w.e, by omega⟩
  dsimp only at tests
  rw [hi, ha, hc, hd, len] at tests
  exact tests l h t lt mix cut

end ConductorDescent.Interval.Upper
