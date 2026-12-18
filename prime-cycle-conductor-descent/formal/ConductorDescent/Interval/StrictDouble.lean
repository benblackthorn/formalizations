module

public import ConductorDescent.Interval.StrictAdjustment
public import ConductorDescent.SmallNorm.BlockLabels

/-!
# Two blocks at odd orders

Under the strict length bounds, each adjusted row at odd order greater than one
splits into two prime cycles. At most one site in total is omitted from them.
-/

public section

namespace ConductorDescent.Interval.Strict

universe u v

open Boundary Finset Time
open scoped Classical

variable {k q r m : ℕ} {G : Type u} [Fintype G] {A : G → ℂ}

/-- The two sorted lengths of the sign adjustment of a row. -/
structure Double (k q r : ℕ) (A : G → ℂ) : Prop where
  left : q.Prime
  right : r.Prime
  low : k.minFac ≤ q
  sorted : q ≤ r
  form : ∃ X, Adjusted A X ∧ SmallNorm.Two k q r X

theorem double_of_bound {p : ℕ} (ko : Odd k) (least : p = k.minFac) (pp : p.Prime)
    (lo : 1 < Fintype.card G) (hi : Fintype.card G + 1 < 4 * p)
    (bound : Fintype.card G < (p - 1) * (p + 1)) (odd : Odd (Fintype.card G))
    (row : IsRow k A) (sign : rowSum A = -1 ∨ rowSum A = 1) :
    ∃ q r, Double k q r A := by
  obtain ⟨X, h, cyc⟩ := adjusted_of_bound ko least pp hi.le bound row sign
  have := h.size
  obtain ⟨i, eq⟩ := odd
  obtain ⟨q, r, qp, rp, small, order, _, parts⟩ :=
    SmallNorm.sorted_two ko least cyc (by omega) ⟨X.card / 2, by omega⟩ (by omega)
  exact ⟨q, r, qp, rp, least.symm.trans_le small, order, X, h, parts⟩

theorem double (ko : Odd k) (least : 7 = k.minFac)
    (lo : 14 ≤ Fintype.card G) (hi : Fintype.card G ≤ 26) (odd : Odd (Fintype.card G))
    (row : IsRow k A) (sign : rowSum A = -1 ∨ rowSum A = 1) :
    ∃ q r, Double k q r A :=
  double_of_bound ko least (by decide) (by omega) (by omega) (by omega) odd row sign

theorem Double.lower {p : ℕ} (h : Double k q r A) (least : p = k.minFac) : p ≤ q :=
  least.trans_le h.low

theorem two_size {X} (h : SmallNorm.Two k q r X) : X.card = q + r := by
  obtain ⟨_, _, a, _, b, _, rfl⟩ := h
  rw [Multiset.card_add, card_cycleBag, card_cycleBag]

theorem Double.total (h : Double k q r A) :
    q + r = Fintype.card G + 1 ∨ q + r + 1 = Fintype.card G := by
  obtain ⟨X, adj, parts⟩ := h.form
  rw [← two_size parts]
  exact adj.size

theorem Double.minus (h : Double k q r A) (eq : q + r = Fintype.card G + 1) :
    rowSum A = -1 ∧ SmallNorm.Two k q r (rowBag (completedRow A)) := by
  obtain ⟨X, adj, parts⟩ := h.form
  obtain ⟨neg, rfl⟩ := adj.minus ((two_size parts).trans eq)
  exact ⟨neg, parts⟩

theorem Double.plus (h : Double k q r A) (eq : q + r + 1 = Fintype.card G) :
    ∃ a ∈ roots k, ∃ b ∈ roots k, rowBag A = {1} + (cycleBag q a + cycleBag r b) := by
  obtain ⟨X, adj, parts⟩ := h.form
  have formula := (adj.plus (by rwa [two_size parts])).2
  obtain ⟨_, _, a, ha, b, hb, rfl⟩ := parts
  exact ⟨a, ha, b, hb, formula⟩

theorem Double.cover (h : Double k q r A) (l : q ∣ m) (r' : r ∣ m) :
    Cover m 2 1 (rowBag A) := by
  obtain ⟨X, adj, parts⟩ := h.form
  exact adj.cover (parts.labels h.left h.right l r')

theorem split_two (hk : k ≠ 0) (qp : q.Prime) (size : q + q = Fintype.card G + 1)
    (h : SmallNorm.Two k q q (rowBag (completedRow A))) :
    SplitsIntoCycles 2 q (completedRow A) := by
  have pack : Packing k (rowBag (completedRow A)) [q, q] := by
    obtain ⟨d, _, a, ha, b, hb, eq⟩ := h
    rw [eq, ← add_zero (cycleBag q b)]
    exact .cons qp d ha (.cons qp d hb .nil)
  exact pack.realize hk qp (by simp) (by rw [Fintype.card_option]; omega)

end ConductorDescent.Interval.Strict
