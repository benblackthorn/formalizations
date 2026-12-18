module

public import ConductorDescent.Applications.LowPlacement
public import ConductorDescent.Applications.NativeOpposite
public import ConductorDescent.Applications.NativeKeys

/-!
# Normalizing time by the zero bins

The nine square units represent the nonzero lags up to sign.
Identify the zero-bin counts paired by the map h ↦ 3−h in the
field of five elements. Two bits record the three resulting
possibilities at each lag.
-/

public section

namespace ConductorDescent.Nineteen.Low

/-- Nonzero squares in the time field, successive powers of four. -/
@[expose]
def times : Finset (ZMod 19) := {1, 4, 16, 7, 9, 17, 11, 6, 5}

/-- One of the two bits of the zero-bin class. -/
@[expose]
def stripe (x : ZMod 5) (k : ℕ) : Bool :=
  if k = 0 then decide (x = 0 ∨ x = 3) else decide (x = 1 ∨ x = 2)

/-- The ordered signature of zero-bin classes after changing the lag unit. -/
@[expose]
def score (u : Word) (a : ZMod 19) : ℕ :=
  OddCatalog.rank (fun j => stripe (hist u (a * 4^(j/2)) 0) (j%2)) 18

/-- Strictly smallest signature at the identity. -/
@[expose]
def Free (u : Word) : Prop := ∀ a ∈ times, a ≠ 1 → score u 1 < score u a

/-- Repetition of the signature after three steps. -/
@[expose]
def Repeated (u : Word) : Prop := ∀ a ∈ times, score u a = score u (7*a)

theorem time_ne : ∀ a ∈ times, a ≠ 0 := by decide +kernel

theorem time_inverse : ∀ a ∈ times, a⁻¹ ∈ times := by decide +kernel

theorem time_mul : ∀ a ∈ times, ∀ b ∈ times, a*b ∈ times := by decide +kernel

theorem score_placed (u : Word) {a l c : ZMod 19} {b : ZMod 5} (s : Bool)
    (ha : a ≠ 0) (hb : b ≠ 0) : score (place u a b c s) l = score u (a*l) := by
  apply SignedKeys.rank_congr
  intro j _
  rw [histogram u ha hb, mul_zero, mul_assoc]

private theorem stripe_pair (x y : ZMod 5) (h : x+y+2 = 0) (k : ℕ) : stripe x k = stripe y k := by
  have ht : ∀ r s : ZMod 5, r+s+2 = 0 →
      stripe r 0 = stripe s 0 ∧ stripe r 1 = stripe s 1 := by decide +kernel
  by_cases hk : k = 0
  · rw [hk]
    exact (ht x y h).1
  simpa only [stripe, ite_eq_right hk, show (1 : ℕ) ≠ 0 by decide, ite_false] using
    (ht x y h).2

theorem Coupled.score_eq {u v : Word} (h : Coupled u v) {a : ZMod 19} (ha : a ≠ 0) :
    score u a = score v a := by
  have h₄ : (4 : ZMod 19) ≠ 0 := by decide
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  apply SignedKeys.rank_congr
  intro j _
  apply stripe_pair
  have he := h _ (mul_ne_zero ha (pow_ne_zero (j/2) h₄)) 0
  rwa [Columns.hist_neg, neg_zero, ite_eq_left rfl] at he

end ConductorDescent.Nineteen.Low
