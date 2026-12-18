module

import ConductorDescent.SmallNorm.SeptPacking
public import ConductorDescent.SmallNorm.SeptSparse

/-!
# Discrepancies outside the principal classes

Use one pair of columns for the two rows together. The bias
twenty-two is enough to avoid negative digits, since each row
has ten sites. When a matching is empty the other row supplies
the entire discrepancy.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

variable {a b c e : Counts} {x y z w : ℕ → ℕ} {p l m : ℕ} {j : ℕ}

/-- The pooled residue for one lag and one of the two comparisons. -/
@[expose]
def pooledDigit (a b : Counts) (j : ℕ) (r : Fin 9) :=
  (22 + a 0 r + b 0 r - (a j r + b j r)) % 5

/-- All eighteen pooled residues. -/
@[expose]
def discrepancy (a b : Counts) : ℕ :=
  number 512 (pooledDigit a b 1) + (number 512 (pooledDigit a b 2) <<< 81)

private theorem columns (a b : Counts) :
    Columns (discrepancy a b) (pooledDigit a b 1) (pooledDigit a b 2) :=
  ⟨rfl, fun _ => Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 5)),
    fun _ => Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 5))⟩

private theorem centre : Columns blank (fun _ => 2) (fun _ => 2) := by
  refine ⟨?_, fun _ => by decide, fun _ => by decide⟩
  decide +kernel

theorem balanced_of_blank (eq : discrepancy a b = blank) :
    Balanced 0 a b := by
  intro j hj hi r
  have read := (columns a b).sum centre (by rw [eq]; decide) r
  have digit : pooledDigit a b j r + 2 = 4 := by
    rcases show j = 1 ∨ j = 2 by omega with rfl | rfl
    · exact read.1
    exact read.2
  unfold pooledDigit at digit
  omega

theorem discrepancy_eq (u : Reads a x) (v : Reads b y) (s : Reads c z) (t : Reads e w)
    (h : ∀ j, j < 3 → ∀ r, (a 0 r + b 0 r + (c j r + e j r)) % 5 =
      (a j r + b j r + (c 0 r + e 0 r)) % 5) :
    discrepancy a b = discrepancy c e := by
  have eq (j : ℕ) (hi : j < 3) : pooledDigit a b j = pooledDigit c e j := by
    funext r
    have := u.bound j hi r
    have := v.bound j hi r
    have := s.bound j hi r
    have := t.bound j hi r
    have := h j hi r
    unfold pooledDigit
    omega
  exact congrArg₂ (fun f g : Fin 9 → ℕ => number 512 f + (number 512 g <<< 81))
    (eq 1 (by decide)) (eq 2 (by decide))

theorem discrepancy_comm (a b : Counts) : discrepancy a b = discrepancy b a := by
  have eq (j : ℕ) : pooledDigit a b j = pooledDigit b a j := by
    funext r
    unfold pooledDigit
    rw [add_right_comm 22, add_comm (a j r)]
  exact congrArg₂ (fun f g : Fin 9 → ℕ => number 512 f + (number 512 g <<< 81))
    (eq 1) (eq 2)

private theorem empty_columns (h : Found m l false) (u : Reads a (gather p l))
    (empty : (support l).card = 0) (hj : j < 3) (r : Fin 9) : a j r = 0 := by
  have low (i : Fin 9) : a j i < 512 := (u.bound j hj i).trans_lt (by decide)
  rw [← read_number low r, ← u.represents _ hj, (few_edges h).1 empty,
    show gather p (13 ^ 4 - 1) j = 0 from rfl]
  simp

theorem single_row (h : Found m l false) (u : Reads a x) (v : Reads b (gather p l))
    (empty : (support l).card = 0) : discrepancy a b = cross x := by
  have eq (j : ℕ) (hj : j < 3) : pooledDigit a b j = digit 0 a j := by
    funext r
    rw [pooledDigit, digit, empty_columns h v empty (by decide : 0 < 3),
      empty_columns h v empty hj]
    have := u.bound j hj r
    omega
  change discrepancy a b = pair 0 x
  refine Eq.trans ?_ (pair_eq u (by decide : 0 ≤ 1)).symm
  exact congrArg₂ (fun f g : Fin 9 → ℕ => number 512 f + (number 512 g <<< 81))
    (eq 1 (by decide)) (eq 2 (by decide))

theorem empty_cross (h : Found m l false) (empty : (support l).card = 0) :
    cross (gather p l) = blank := by
  rw [(few_edges h).1 empty, show gather p (13 ^ 4 - 1) = fun _ => 0 from rfl]
  decide

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
