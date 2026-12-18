module

public import ConductorDescent.SmallNorm.Separation
public import ConductorDescent.SmallNorm.TernaryReflectionData
public import ConductorDescent.SmallNorm.TernaryTraversal

/-!
# Traversing the bounded readings

The comparisons from the first two reflected pairs are tested
as soon as the relevant positions have been read. The remaining
five positions are visited only after both comparisons pass.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

variable {n : ℕ} {p : Equiv.Perm (Fin 11)}

theorem early_verified (hn : n < 60) (y : Fin 11) :
    early n (maxima n) (certificate n y.val) y := by
  have h : ∀ i : Fin 60, ∀ j : Fin 11,
      early i.val (maxima i.val) (certificate i.val j.val) j := by decide +kernel
  exact h ⟨n, hn⟩ y

theorem late_verified (hn : n < 60) (y t : Fin 11) :
    late n (maxima n) (certificate n (keyAt y.val t.val)) y t := by
  have h : ∀ i : Fin 60, ∀ j k : Fin 11,
      late i.val (maxima i.val) (certificate i.val (keyAt j.val k.val)) j k := by decide +kernel
  exact h ⟨n, hn⟩ y t

/-- Test the first pair of unanchored indices against its reflection bound. -/
@[expose]
def forward (m x y : ℕ) : Bool := x ≤ Time.digit m y

/-- After equality at the first pair, test the second pair against its bound. -/
@[expose]
def follow (m x y z t : ℕ) : Bool :=
  (x != Time.digit m y) || z ≤ Time.digit m (keyAt y t)

theorem forward_of_first (hn : n < 60) (h : First n p) (a : p 0 = 0) (b : p 1 = 1) :
    forward (maxima n) (p 2).val (p 3).val = true :=
  decide_eq_true ((early_verified hn (p 3)).apply h a b)

theorem follow_of_first (hn : n < 60) (h : First n p) (a : p 0 = 0) (b : p 1 = 1) :
    follow (maxima n) (p 2).val (p 3).val (p 4).val (p 5).val = true := by
  rw [follow, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq]
  by_cases tie : (p 2).val = Time.digit (maxima n) (p 3).val
  · exact .inr ((late_verified hn _ _).apply h a b tie)
  exact .inl tie

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
