module

public import ConductorDescent.Applications.ArcRestrictions

/-!
# The sign obstruction after normalization

An independent reflection preserves the two difference tests.
A common rotation by one step exchanges the two tests.
Apply the one-step assertion repeatedly.
-/

public section

namespace ConductorDescent.Pentagon.Parity

private abbrev Works (k x y : Digit 5) :=
  signMap k (x-y) = signMap k x - signMap k y

private theorem reflected : ∀ x y : Digit 5,
    (Works 1 (-x) (-y) → Works 1 x y) ∧ (Works 2 (-x) (-y) → Works 2 x y) :=
  by decide +kernel

private theorem rotated : ∀ x y : Digit 5,
    (Works 1 (13*x) (13*y) → Works 2 x y) ∧ (Works 2 (13*x) (13*y) → Works 1 x y) :=
  by decide +kernel

variable {F G : Row} {u t : Bool} {k : Digit 5}

private theorem undo_reflection (hk : k = 1 ∨ k = 2)
    (h : Carries k (stock (shift u t F))) : Carries k (stock F) := by
  intro x y hx hy
  simp only [Carries, shifted_stock] at h
  cases u
  · exact h x y hx hy
  have he := h (-x) (-y)
  simp only [ite_true, neg_neg] at he
  rcases hk with rfl | rfl
  · exact (reflected x y).1 (he hx hy)
  exact (reflected x y).2 (he hx hy)

private theorem retrieve (h : Carries k (stock (spin 1 F))) :
    ∀ x y, 0 < stock F x → 0 < stock F y → Works k (13*x) (13*y) := by
  have he (x : Digit 5) : stock (spin 1 F) (13*x) = stock F x := by
    change stock F (2^1*(13*x)) = stock F x
    rw [pow_one, ← mul_assoc, show (2 : Digit 5)*13 = 1 by decide, one_mul]
  intro x y hx hy
  exact h _ _ (by rwa [he]) (by rwa [he])

private theorem once (h : Blocked (stock F) (stock G)) :
    Blocked (stock (spin 1 F)) (stock (spin 1 G)) := by
  rintro k (rfl | rfl) ⟨ha,hb⟩
  · exact h 2 (Or.inr rfl) ⟨fun x y hx hy => (rotated x y).1 (retrieve ha x y hx hy),
      fun x y hx hy => (rotated x y).1 (retrieve hb x y hx hy)⟩
  exact h 1 (Or.inl rfl) ⟨fun x y hx hy => (rotated x y).2 (retrieve ha x y hx hy),
    fun x y hx hy => (rotated x y).2 (retrieve hb x y hx hy)⟩

theorem blocked_shift (h : Blocked (stock F) (stock G)) (u t v w : Bool) :
    Blocked (stock (shift u t F)) (stock (shift v w G)) := by
  rintro k hk ⟨ha,hb⟩
  exact h _ hk ⟨undo_reflection hk ha, undo_reflection hk hb⟩

theorem blocked_spin (h : Blocked (stock F) (stock G)) (a : ℕ) :
    Blocked (stock (spin a F)) (stock (spin a G)) := by
  induction a with
  | zero => rwa [spin_zero, spin_zero]
  | succ a ih =>
    have he := once ih
    rwa [spin_add, spin_add, Nat.add_comm 1 a] at he

end ConductorDescent.Pentagon.Parity
