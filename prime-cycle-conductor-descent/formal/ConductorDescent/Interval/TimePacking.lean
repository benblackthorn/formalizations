module

public import ConductorDescent.Interval.ListCycles
import ConductorDescent.Interval.Realization

/-!
# Recording the cycle lengths at order twenty-seven

The order only matters for induction. Keeping the list attached to
a particular splitting lets several different power counts use the
same lengths.
-/

public section

namespace ConductorDescent.Interval.Time

universe u v

open Boundary Finset
open scoped Classical

/-- A partition into rotated prime cycles with prescribed lengths. -/
inductive Packing (k : ℕ) : Multiset ℂ → List ℕ → Prop where
  | nil : Packing k 0 []
  | cons {q : ℕ} {a : ℂ} {X L} (qp : q.Prime) (dv : q ∣ k) (ha : a ∈ roots k)
      (tail : Packing k X L) : Packing k (cycleBag q a + X) (q :: L)

variable {k p q : ℕ} {X : Multiset ℂ} {L : List ℕ}

theorem lengths (h : Cycles k X) : ∃ L, Packing k X L := by
  induction h with
  | nil => exact ⟨[], .nil⟩
  | cons q a qp dv ha _ ih =>
    obtain ⟨L, tail⟩ := ih
    exact ⟨q :: L, .cons qp dv ha tail⟩

theorem Packing.total (h : Packing k X L) : L.sum = X.card := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ ih => rw [List.sum_cons, Multiset.card_add, card_cycleBag, ih]

theorem Packing.part (h : Packing k X L) (inL : q ∈ L) :
    q.Prime ∧ q ∣ k ∧ ∃ a ∈ roots k, cycleBag q a ≤ X := by
  induction h with
  | nil => simp at inL
  | @cons r a _ _ rp dv ha _ ih =>
    rcases List.mem_cons.mp inL with rfl | rem
    · exact ⟨rp, dv, a, ha, le_self_add⟩
    · obtain ⟨qp, qd, b, hb, sub⟩ := ih rem
      exact ⟨qp, qd, b, hb, sub.trans le_add_self⟩

theorem Packing.realize {G : Type u} [Fintype G] {A : G → ℂ}
    (h : Packing k (rowBag A) L) (hk : k ≠ 0) (pp : p.Prime)
    (only : ∀ q ∈ L, q = p) {n : ℕ} (size : Fintype.card G = n * p) :
    SplitsIntoCycles n p A := by
  have cycles {X L} (part : Packing k X L) (sel : ∀ q ∈ L, q = p) :
      ∃ c : Fin L.length → ℂ, (∀ i, c i ∈ roots k) ∧ X = ∑ i, cycleBag p (c i) := by
    induction part with
    | nil => exact ⟨Fin.elim0, fun i => Fin.elim0 i, by simp⟩
    | @cons q a X L qp _ ha tail ih =>
      obtain rfl := sel q (by simp)
      obtain ⟨c, hc, eq⟩ := ih (fun i hi => sel i (List.mem_cons_of_mem _ hi))
      refine ⟨Fin.cons a c, ?_, ?_⟩
      · intro i
        refine Fin.cases ha (fun j => ?_) i
        rw [Fin.cons_succ]
        exact hc j
      · simp only [List.length_cons, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, eq]
  have count (L : List ℕ) (sel : ∀ q ∈ L, q = p) : L.sum = L.length * p := by
    induction L with
    | nil => simp
    | cons a L ih =>
      rw [List.sum_cons, List.length_cons, Nat.succ_mul, ih
        (fun i hi => sel i (List.mem_cons_of_mem _ hi)), sel a (by simp), add_comm]
  have eq := h.total
  rw [count L only, card_rowBag, size] at eq
  obtain rfl := Nat.eq_of_mul_eq_mul_right pp.pos eq
  obtain ⟨c, hc, rows⟩ := cycles h only
  exact realize_cycles pp.pos c (fun j => Complex.norm_eq_one_of_pow_eq_one (hc j) hk) rows

variable {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}

theorem lag (least : 7 = k.minFac) (n : Fintype.card G = 27) (ko : Odd k)
    (pair : (A, B) ∈ legendrePairs k G) {t : G} (ne : t ≠ 1) :
    ∃ L, Packing k (rowBag (correctedList A B t)) L ∧ L.sum = 56 := by
  obtain ⟨L, h⟩ := lengths (corrected_cycles ko least (.inr (.inr ⟨by decide, n.le⟩)) pair ne)
  exact ⟨L, h, h.total.trans (by rw [corrected_length, n])⟩

end ConductorDescent.Interval.Time
