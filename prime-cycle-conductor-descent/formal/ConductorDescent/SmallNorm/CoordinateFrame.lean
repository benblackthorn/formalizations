module

public import ConductorDescent.SmallNorm.CyclicPositions

/-!
# Reduced finite checks for the small odd groups

A coordinate frame records the origin, the unit, a list of free
positions and one linear form per site. For a cyclic numbering,
each free position lies between two and the group order minus one.
The sums of powers are necessary checks for a permutation or for
a balanced map to three colors.
-/

public section

namespace ConductorDescent.SmallNorm.Time

open Finset

universe u

/-- A choice of coordinates and the linear forms for all sites. -/
structure Frame (n r : ℕ) where
  /-- Site assigned coordinate zero. -/
  origin : Fin n
  /-- Site assigned coordinate one in a cyclic numbering. -/
  unit : Fin n
  /-- Sites whose coordinates supply the free variables of the linear forms. -/
  free : Fin r → Fin n
  /-- Packed coefficients of the coordinate form at each site. -/
  forms : Fin n → ℕ

namespace Frame

variable {G : Type u} [CommGroup G] {n d r : ℕ}
  {D : Fin d → ℕ} {W : Fin n → ℕ} {t : Fin n ≃ G} {R : Frame n r} {Z : Fin n → ℕ}

/-- The two anchors and the free variables are compatible.
Every site is certified by a weight giving its claimed form. -/
@[expose]
def Ready (R : Frame n r) (D : Fin d → ℕ) (W : Fin n → ℕ) (Z : Fin n → ℕ) : Prop :=
  R.origin ≠ R.unit ∧ (∀ j, R.free j ≠ R.origin ∧ R.free j ≠ R.unit) ∧
    ∀ i, Line D W R.origin R.unit R.free i (R.forms i) (Z i)

/-- Positions for the three-color test when both anchors have color zero. -/
@[expose]
def colors (R : Frame 9 r) (y : Fin r → Fin 3) (i : Fin 9) : ℕ :=
  form 3 (R.forms i) 0 (fun j => (y j).val)

/-- Positions for a cyclic group, with the free times starting at two. -/
@[expose]
def times (R : Frame n r) (y : Fin r → Fin (n - 2)) (i : Fin n) : ℕ :=
  form n (R.forms i) 1 (fun j => (y j).val + 2)

/-- A necessary test for a permutation. -/
@[expose]
def total (R : Frame n r) (y : Fin r → Fin (n - 2)) : ℕ :=
  ∑ i, 2 ^ R.times y i

theorem recover (ok : R.Ready D W Z) (odd : Odd n) (pos : 1 < n)
    (sys : Equations D W t) {x : Fin n ≃ Fin n} (num : Numbered t R.origin R.unit x) :
    ∃ y, (∀ i, (x i).val = R.times y i) ∧ R.total y = ∑ i : Fin n, 2 ^ i.val := by
  have low (j) : 2 ≤ (x (R.free j)).val := by
    have nz : (x (R.free j)).val ≠ (x R.origin).val :=
      fun e => (ok.2.1 j).1 (x.injective (Fin.ext e))
    have ne : (x (R.free j)).val ≠ (x R.unit).val :=
      fun e => (ok.2.1 j).2 (x.injective (Fin.ext e))
    rw [num.origin] at nz
    rw [num.unit pos] at ne
    omega
  let y : Fin r → Fin (n - 2) := fun j => ⟨(x (R.free j)).val - 2, by have := low j; omega⟩
  have val (j) : (y j).val + 2 = (x (R.free j)).val := Nat.sub_add_cancel (low j)
  have eq (i) : (x i).val = R.times y i := by
    simpa only [times, val, num.unit pos] using num.positions.eval odd sys (ok.2.2 i)
  refine ⟨y, eq, ?_⟩
  simp only [total, ← eq]
  exact Equiv.sum_comp x (fun i => 2 ^ i.val)

theorem nine {W : Fin 9 → ℕ} {t : Fin 9 ≃ G} {R : Frame 9 r} {Z : Fin 9 → ℕ}
    (ok : R.Ready D W Z) (sys : Equations D W t)
    (unbalanced : ∀ y, (∑ i, 16 ^ R.colors y i) ≠ (819 : ℕ)) :
    ∃ x, Numbered t R.origin R.unit x ∧
      ∃ y, (∀ i, (x i).val = R.times y i) ∧ R.total y = 511 := by
  have odd : Odd 9 := by decide
  rcases nine_cases t ok.1 with ⟨x, pos, unit, sum⟩ | ⟨x, num⟩
  · let y := x ∘ R.free
    have eq (i) : (x i).val = R.colors y i := by
      rw [pos.eval odd sys (ok.2.2 i), unit]
      rfl
    exact (unbalanced y (by simpa only [← eq] using sum)).elim
  obtain ⟨y, eq, cnt⟩ := recover ok odd (by decide) sys num
  exact ⟨x, num, y, eq, cnt.trans (by decide)⟩

theorem eleven {W : Fin 11 → ℕ} {t : Fin 11 ≃ G} {R : Frame 11 r} {Z : Fin 11 → ℕ}
    (ok : R.Ready D W Z) (sys : Equations D W t) :
    ∃ x, Numbered t R.origin R.unit x ∧
      ∃ y, (∀ i, (x i).val = R.times y i) ∧ R.total y = 2047 := by
  obtain ⟨x, num⟩ := numbered_prime t (by decide : Nat.Prime 11) ok.1
  obtain ⟨y, eq, cnt⟩ := recover ok (by decide) (by decide) sys num
  exact ⟨x, num, y, eq, cnt.trans (by decide)⟩

end Frame

end ConductorDescent.SmallNorm.Time

namespace ConductorDescent.SmallNorm.Time

variable {α : Type*}

theorem tuple_one {P : (Fin 1 → α) → Prop} (h : ∀ a, P ![a]) (f : Fin 1 → α) : P f := by
  have e : ![f 0] = f := by funext i; fin_cases i; rfl
  exact e ▸ h (f 0)

theorem tuple_two {P : (Fin 2 → α) → Prop} (h : ∀ a b, P ![a, b]) (f : Fin 2 → α) : P f := by
  have e : ![f 0, f 1] = f := by funext i; fin_cases i <;> rfl
  exact e ▸ h (f 0) (f 1)

theorem tuple_three {P : (Fin 3 → α) → Prop} (h : ∀ a b c, P ![a, b, c])
    (f : Fin 3 → α) : P f := by
  have e : ![f 0, f 1, f 2] = f := by funext i; fin_cases i <;> rfl
  exact e ▸ h (f 0) (f 1) (f 2)

theorem tuple_four {P : (Fin 4 → α) → Prop} (h : ∀ a b c d, P ![a, b, c, d])
    (f : Fin 4 → α) : P f := by
  have e : ![f 0, f 1, f 2, f 3] = f := by funext i; fin_cases i <;> rfl
  exact e ▸ h (f 0) (f 1) (f 2) (f 3)

end ConductorDescent.SmallNorm.Time
