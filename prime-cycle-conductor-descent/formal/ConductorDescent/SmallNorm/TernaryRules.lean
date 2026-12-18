module

public import ConductorDescent.SmallNorm.TernaryFirst

/-!
# Certificates for restricting the next occurrence

A restriction has a support mask. It is active if every occurrence
in that support is still unused. The certificate gives a permutation,
its inverse and a change of coordinates. The permutation fixes the
two anchors and everything outside the support, and decreases the
specified occurrence. A mask containing the first anchor is never
active.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

variable {n r m d : ℕ} {x : Fin 11} {p : Equiv.Perm (Fin 11)}

/-- One support mask per occurrence. -/
@[expose]
def support (m x : ℕ) := (m >>> (11 * x)) % 2048

/-- The occurrence must remain and its restriction must be inactive. -/
@[expose]
def allowed (m r x : ℕ) : Bool :=
  r.testBit x && (r &&& support m x) != support m x

/-- Image of an occurrence under the permutation in the low 44 bits of the witness. -/
@[expose]
def imageAt (d : ℕ) (j : Fin 11) : Fin 11 :=
  ⟨((d >>> (4 * j.val)) % 16) % 11, Nat.mod_lt _ (by decide)⟩

/-- The lower 44 bits encode the permutation and the next 44 its inverse. -/
@[expose]
def rule (n m d : ℕ) (x : Fin 11) : Prop :=
  (support m x.val).testBit 0 = true ∨
    (different (d >>> 88) = true ∧ imageAt d 0 = 0 ∧ imageAt d 1 = 1 ∧
      imageAt d x < x ∧ ∀ j, imageAt (d >>> 44) (imageAt d j) = j ∧
        ((support m x.val).testBit j.val = false → imageAt d j = j) ∧
        move (d >>> 88) (label n (imageAt d j)) = label n j)

instance ruleDec (n m d : ℕ) (x : Fin 11) : Decidable (rule n m d x) := by
  unfold rule
  infer_instance

private theorem outside (subset : r &&& m = m) {j : ℕ} (used : r.testBit j = false) :
    m.testBit j = false := by
  have t := congrArg (fun a : ℕ => a.testBit j) subset
  simpa only [Nat.testBit_and, used, Bool.false_and] using t.symm

theorem allowed_of_rule (f : First n p) (h : rule n m d x) (i : Fin 11) (eq : p i = x)
    (zero : r.testBit 0 = false) (available : r.testBit x.val = true)
    (read : ∀ j, j < i → r.testBit (p j).val = false) :
    allowed m r x.val = true := by
  rw [allowed, Bool.and_eq_true, bne_iff_ne]
  refine ⟨available, fun sub => ?_⟩
  rcases h with anchored | ⟨orig, a, b, lower, each⟩
  · exact Bool.false_ne_true ((outside sub zero).symm.trans anchored)
  have inj : Function.Injective (imageAt d) :=
    (show Function.LeftInverse (imageAt (d >>> 44)) (imageAt d) from fun j => (each j).1).injective
  let g := Equiv.ofBijective (imageAt d) (Finite.injective_iff_bijective.mp inj)
  have s : Symmetry n (d >>> 88) g := ⟨orig, fun j => (each j).2.2⟩
  have le := f.direct _ _ s a b i (fun j hj => (each _).2.1 (outside sub (read j hj)))
  rw [eq] at le
  exact lower.not_ge le

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
