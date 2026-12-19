module

public import ConductorDescent.SmallNorm.SeptProgram
public import ConductorDescent.SmallNorm.FibreChoice

/-!
# The six possible edges

Forget directions and residues in a matching. An unordered edge
determines a cube ratio up to inversion. Two distinct cube ratios
that are not inverses therefore have disjoint edge sets.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

open Finset

variable {k m l n a b : ℕ} {H : ℕ → ℂ} {q r : ℂ} {i : Fin 6}

/-- The unordered edges present in a matching. -/
@[expose]
def support (l : ℕ) : Finset (Fin 6) := univ.filter (fun i => carries (edge i.val) l)

theorem mem_support : i ∈ support l ↔ carries (edge i.val) l = true := by
  simp [support]

theorem endpoints (i : Fin 6) : edge i / 4 < 4 ∧ edge i % 4 < edge i / 4 :=
  (by decide : ∀ i : Fin 6, edge i / 4 < 4 ∧ edge i % 4 < edge i / 4) i

theorem edge_of_lt (ha : a < 4) (hb : b < a) :
    ∃ i : Fin 6, edge i / 4 = a ∧ edge i % 4 = b :=
  (by decide : ∀ a b : Fin 4, b.val < a.val →
    ∃ i : Fin 6, edge i / 4 = a.val ∧ edge i % 4 = b.val) ⟨a, ha⟩ ⟨b, hb.trans ha⟩ hb

/-- The matching is produced by the specified ratio. -/
structure Route (m : ℕ) (H : ℕ → ℂ) (q : ℂ) (l : ℕ) : Prop where
  bound : l < 13 ^ 4
  allowed : Allowed m l
  select : Selection m H q l

theorem route_for (bs : Bases k m H) (hq : q ∈ roots k) (ne : q ^ 3 ≠ 1) :
    ∃ l, Route m H q l := by
  obtain ⟨l, low, ok, sel⟩ := selection bs hq ne
  exact ⟨l, low, ok, sel⟩

theorem Route.found (u : Route m H q l) (bs : Bases k m H) : Found m l false :=
  Fibre.found bs.pos bs.bound u.bound u.allowed (by simp)

private theorem directed (u : Route m H q l) (ha : a < 4) (hb : b < 4)
    (eq : slot l a / 3 = b) : a < m ∧ b < m ∧ H a ^ 3 = q ^ 3 * H b ^ 3 := by
  obtain ⟨x, y, _⟩ := u.allowed.1 ⟨a, ha⟩ (show slot l a < 12 by omega)
  have z : b < m := by rw [← eq]; exact y
  have v := (u.select a b (slot l a % 3) x z (Nat.mod_lt _ (by decide))).mp (by omega)
  have cube := congrArg (· ^ 3) v
  rw [mul_pow, period_cube, mul_one, mul_pow] at cube
  exact ⟨x, z, cube⟩

/-- Either direction gives the necessary equation on the representatives. -/
@[expose]
def Connects (H : ℕ → ℂ) (u : ℂ) (a b : ℕ) : Prop :=
  H a ^ 3 = u * H b ^ 3 ∨ H b ^ 3 = u * H a ^ 3

theorem Route.connection (u : Route m H q l) (hi : i ∈ support l) :
    edge i / 4 < m ∧ edge i % 4 < m ∧ Connects H (q ^ 3) (edge i / 4) (edge i % 4) := by
  obtain ⟨h, j⟩ := endpoints i
  rw [mem_support, carries_def, Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at hi
  rcases hi with eq | eq
  · obtain ⟨x, y, z⟩ := directed u h (j.trans h) eq
    exact ⟨x, y, .inl z⟩
  obtain ⟨x, y, z⟩ := directed u (j.trans h) h eq
  exact ⟨y, x, .inr z⟩

private theorem incompatible_edges (bs : Bases k m H) (ha : a < m) (hb : b < m)
    (x : Connects H (q ^ 3) a b) (y : Connects H (r ^ 3) a b)
    (ne : q ^ 3 ≠ r ^ 3) (inv : q ^ 3 * r ^ 3 ≠ 1) : False := by
  have u := pow_ne_zero 3 (bs.ne ha)
  have v := pow_ne_zero 3 (bs.ne hb)
  rcases x with x | x <;> rcases y with y | y
  · exact ne (mul_right_cancel₀ v (x.symm.trans y))
  · exact inv (mul_right_cancel₀ u (by rw [mul_assoc, ← y, ← x, one_mul]))
  · exact inv (mul_right_cancel₀ v (by rw [mul_assoc, ← y, ← x, one_mul]))
  exact ne (mul_right_cancel₀ u (x.symm.trans y))

theorem disjoint_edges (bs : Bases k m H) (u : Route m H q l) (v : Route m H r n)
    (ne : q ^ 3 ≠ r ^ 3) (inv : q ^ 3 * r ^ 3 ≠ 1) :
    Disjoint (support l) (support n) := by
  apply disjoint_left.mpr
  intro i hi hj
  obtain ⟨x, y, z⟩ := u.connection hi
  exact incompatible_edges bs x y z (v.connection hj).2.2 ne inv

private theorem allBefore_of {f : ℕ → Bool} (h : ∀ i, i < n → f i = true) :
    allBefore f n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [allBefore_succ, Bool.and_eq_true]
    exact ⟨ih fun i hi => h i (by omega), h n (by omega)⟩

theorem Route.separated (u : Route m H q l)
    (h : Disjoint (support l) (support n)) : separate l n = true := by
  apply allBefore_of
  intro i hi
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  by_cases low : 12 ≤ slot l i
  · exact Or.inl low
  right
  have j : slot l i / 3 < 4 := by omega
  have ne : slot l i / 3 ≠ i := (u.allowed.1 ⟨i, hi⟩ (lt_of_not_ge low)).2.2
  have same : carries (4 * i + slot l i / 3) n = true ↔
      slot n i / 3 = slot l i / 3 ∨ slot n (slot l i / 3) / 3 = i := by
    simp only [carries_def, Bool.or_eq_true, beq_iff_eq, show (4 * i + slot l i / 3) / 4 = i
      by omega, show (4 * i + slot l i / 3) % 4 = slot l i / 3 by omega]
  apply Bool.eq_false_iff.mpr
  intro bad
  rw [same] at bad
  rcases lt_or_gt_of_ne ne with less | less
  · obtain ⟨e, a, b⟩ := edge_of_lt hi less
    exact disjoint_left.mp h (show e ∈ support l by simp [mem_support, carries_def, a, b])
      (by simpa [mem_support, carries_def, a, b] using bad)
  obtain ⟨e, a, b⟩ := edge_of_lt j less
  exact disjoint_left.mp h (show e ∈ support l by simp [mem_support, carries_def, a, b])
    (by simpa [mem_support, carries_def, a, b] using bad.symm)

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
