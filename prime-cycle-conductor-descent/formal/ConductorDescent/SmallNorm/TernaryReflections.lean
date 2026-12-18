module

public import ConductorDescent.SmallNorm.Separation
public import ConductorDescent.SmallNorm.TernaryRules

/-!
# The two comparisons under reflection

A reflection interchanges the anchors. Combined with a suitable
renaming it preserves the anchored reading. Compare the first pair
of positions. If both positions are fixed after the change, one
can instead compare the next pair.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

variable {n m d : ℕ} {y t : Fin 11} {p : Equiv.Perm (Fin 11)}

/-- Slot of the second reflection bound for two occurrence indices from 0 to 10. -/
@[expose]
def keyAt (y t : ℕ) := 11 + 11 * y + t

/-- Witness of a template symmetry interchanging the two anchors. -/
@[expose]
def reversing (n d : ℕ) : Prop :=
  different (d >>> 88) = true ∧ imageAt d 0 = 1 ∧ imageAt d 1 = 0 ∧
    ∀ j, imageAt (d >>> 44) (imageAt d j) = j ∧
      move (d >>> 88) (label n (imageAt d j)) = label n j

instance reversingDec (n d : ℕ) : Decidable (reversing n d) := by
  unfold reversing
  infer_instance

/-- The first bound is unrestricted or attained by the given reversing symmetry. -/
@[expose]
def early (n m d : ℕ) (y : Fin 11) : Prop :=
  11 ≤ Time.digit m y.val ∨
    (reversing n d ∧ (imageAt d y).val = Time.digit m y.val)

instance earlyDec (n m d : ℕ) (y : Fin 11) : Decidable (early n m d y) := by
  unfold early
  infer_instance

/-- The second bound is unrestricted or attained by a symmetry preserving the first tie. -/
@[expose]
def late (n m d : ℕ) (y t : Fin 11) : Prop :=
  11 ≤ Time.digit m (keyAt y.val t.val) ∨
    (reversing n d ∧ (imageAt d y).val = Time.digit m y.val ∧
      imageAt d (imageAt d y) = y ∧ (imageAt d t).val = Time.digit m (keyAt y.val t.val))

instance lateDec (n m d : ℕ) (y t : Fin 11) : Decidable (late n m d y t) := by
  unfold late
  infer_instance

private theorem reversing.bound (h : reversing n d) (f : First n p) (i : Fin 11)
    (fixed : ∀ j, j < i → imageAt d (p (reflect j)) = p j) :
    p i ≤ imageAt d (p (reflect i)) := by
  obtain ⟨orig, a, b, each⟩ := h
  have inj : Function.Injective (imageAt d) :=
    (show Function.LeftInverse (imageAt (d >>> 44)) (imageAt d) from fun j => (each j).1).injective
  let g := Equiv.ofBijective (imageAt d) (Finite.injective_iff_bijective.mp inj)
  have s : Symmetry n (d >>> 88) g := ⟨orig, fun j => (each j).2⟩
  exact f.backward _ _ s a b i fixed

theorem early.apply (h : early n m d (p 3)) (f : First n p) (a : p 0 = 0) (b : p 1 = 1) :
    (p 2).val ≤ Time.digit m (p 3).val := by
  rcases h with big | ⟨r, eq⟩
  · exact (p 2).isLt.le.trans big
  rw [← eq]
  refine r.bound f 2 ?_
  intro j hj
  have : j = 0 ∨ j = 1 := by omega
  rcases this with rfl | rfl
  · rw [show reflect 0 = 1 from rfl, a, b, r.2.2.1]
  rw [show reflect 1 = 0 from rfl, a, b, r.2.1]

theorem late.apply (h : late n m d (p 3) (p 5)) (f : First n p)
    (a : p 0 = 0) (b : p 1 = 1) (tie : (p 2).val = Time.digit m (p 3).val) :
    (p 4).val ≤ Time.digit m (keyAt (p 3).val (p 5).val) := by
  rcases h with big | ⟨r, eq, back, cap⟩
  · exact (p 4).isLt.le.trans big
  have pair : imageAt d (p 3) = p 2 := Fin.ext (eq.trans tie.symm)
  rw [← cap]
  refine r.bound f 4 ?_
  intro j hj
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · rw [show reflect 0 = 1 from rfl, a, b, r.2.2.1]
  · rw [show reflect 1 = 0 from rfl, a, b, r.2.1]
  · exact pair
  rw [show reflect 3 = 2 from rfl, ← pair, back]

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
