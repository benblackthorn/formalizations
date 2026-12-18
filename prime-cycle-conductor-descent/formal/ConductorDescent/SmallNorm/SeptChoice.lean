module

public import ConductorDescent.SmallNorm.SeptArms
import ConductorDescent.SmallNorm.SeptSparse
public import ConductorDescent.SmallNorm.SeptAgreement

/-!
# A common first seventh root

At most one inverse pair can use more than the permitted
number of edges. For four classes this uses the preceding
six-edge obstruction. If a word instead asks to avoid one
edge, that request also excludes at most one inverse pair.
There is therefore a common first choice for the two words.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

open Finset Boundary

variable {d : Bool} {s : Verdict} {k m n p q u v : ℕ} {H K : ℕ → ℂ}
  {l r : Fin 3 → ℕ} {i j t : Fin 3}

theorem edge_bound (S : Finset (Fin 6)) (low : ∀ i ∈ S, edge i / 4 < m) :
    (m ≤ 2 → S.card ≤ 1) ∧ (m ≤ 3 → S.card ≤ 3) := by
  have cap (a : ℕ) (ha : m ≤ a) :
      S ⊆ univ.filter (fun i : Fin 6 => edge i / 4 < a) :=
    fun i hi => mem_filter.mpr ⟨mem_univ _, (low i hi).trans_le ha⟩
  exact ⟨fun h => (card_le_card (cap 2 h)).trans (by decide),
    fun h => (card_le_card (cap 3 h)).trans (by decide)⟩

theorem five_edges {S : Finset (Fin 6)} (h : S ≠ univ) : S.card ≤ 5 := by
  have lt := card_lt_card (lt_of_le_of_ne (subset_univ S) h)
  exact Nat.le_of_lt_succ (by simpa using lt : S.card < 6)

private theorem two_sizes (bs : Bases k m H) {a b : ℕ} (u : Route m H (arm i) a)
    (v : Route m H (arm j) b) (ne : i ≠ j) :
    (support a).card ≤ m - 2 ∨ (support b).card ≤ m - 2 := by
  have low (x : Fin 6) (hx : x ∈ support a ∪ support b) : edge x / 4 < m :=
    (mem_union.mp hx).elim (fun h => (u.connection h).1) (fun h => (v.connection h).1)
  obtain ⟨one, three⟩ := edge_bound _ low
  have five := five_edges (missed_edge bs u v)
  have eq := card_union_of_disjoint
    (disjoint_edges bs u v (arm_distinct ne) (not_inverse i j))
  omega

private theorem either_good (bs : Bases k m H) (hit : permits s d m p u = true)
    (rs : ∀ i, Route m H (arm i) (l i)) (ne : i ≠ j) :
    Good m (l i) u ∨ Good m (l j) u := by
  by_cases zero : u = 0
  · subst u
    exact two_sizes bs (rs i) (rs j) ne
  obtain ⟨hi, hj⟩ := avoided hit zero
  obtain ⟨x, a, b⟩ := edge_of_lt (hi.trans_le bs.bound) hj
  have eq : edge x = u := by omega
  simp only [Good, ite_eq_right zero, ← Bool.not_eq_true]
  by_contra! bad
  have separate := disjoint_edges bs (rs i) (rs j) (arm_distinct ne) (not_inverse i j)
  exact disjoint_left.mp separate (show x ∈ support (l i) by rw [mem_support, eq]; exact bad.1)
    (by rw [mem_support, eq]; exact bad.2)

private theorem common {P Q : Fin 3 → Prop}
    (a : ∀ i j, i ≠ j → P i ∨ P j) (b : ∀ i j, i ≠ j → Q i ∨ Q j) :
    ∃ i, P i ∧ Q i := by
  by_contra! none
  have := a 0 1 (by decide)
  have := a 0 2 (by decide)
  have := a 1 2 (by decide)
  have := b 0 1 (by decide)
  have := b 0 2 (by decide)
  have := b 1 2 (by decide)
  grind

theorem first_choice (a : Bases k m H) (b : Bases k n K)
    (left : permits s d m p u = true) (right : permits s d n q v = true)
    (ls : ∀ i, Route m H (arm i) (l i)) (rs : ∀ i, Route n K (arm i) (r i)) :
    ∃ i, compare s d m p (l i) = true ∧ compare s d n q (r i) = true := by
  obtain ⟨i, x, y⟩ := common (P := fun i => Good m (l i) u) (Q := fun i => Good n (r i) v)
    (fun _ _ ne => either_good a left ls ne) (fun _ _ ne => either_good b right rs ne)
  exact ⟨i, permitted left a.bound ((ls i).found a) x, permitted right b.bound ((rs i).found b) y⟩

theorem three_routes (a : Bases k m H) (ls : ∀ i, Route m H (arm i) (l i))
    (ij : i ≠ j) (it : i ≠ t) (jt : j ≠ t) : Triple m (l i) (l j) (l t) := by
  have sep (i j : Fin 3) (ne : i ≠ j) : separate (l i) (l j) = true :=
    (ls i).separated (disjoint_edges a (ls i) (ls j) (arm_distinct ne) (not_inverse i j))
  exact ⟨(ls j).found a, (ls t).found a, sep i j ij, sep i t it, sep j t jt⟩

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
