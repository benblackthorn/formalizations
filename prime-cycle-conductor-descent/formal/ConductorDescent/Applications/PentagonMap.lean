module

public import ConductorDescent.Applications.PentagonWords

/-!
# Sending one digit system to another

A map of alphabets fixing zero sends complete rows to complete
rows if the fibres over any two letters of a target pentagon
differ by a common translation preserving each source pentagon. It also preserves
the lag equations when it takes the differences seen within
each row to the corresponding differences of the new digits.
-/

public section

namespace ConductorDescent.Pentagon

variable {q r : ℕ} {u v : Word q} {f : Digit q → Digit r}

/-- The fibres over one pentagon are translates by fifth roots. -/
structure Transfer (f : Digit q → Digit r) : Prop where
  zero : f 0 = 0
  move : ∀ b c, 5*b = 5*c → ∃ z, 5*z = 0 ∧ ∀ d, (f (d+z) = c ↔ f d = b)

/-- Preservation of the differences present on a word. -/
@[expose]
def Respects (f : Digit q → Digit r) (u : Word q) : Prop :=
  ∀ i j, f (u i-u j) = f (u i)-f (u j)

/-- Lag differences with a fixed first site. -/
@[expose]
def differences (u : Word q) (t : ZMod 24) : Word q := fun i => u i-u (i-t)

/-- Multiplicity with the extra occurrence of zero. -/
@[expose]
def fixed (u : Word q) (d : Digit q) := number u d + mark d

theorem pooled_iff : Pooled u v ↔ ∀ t : ZMod 24, t ≠ 0 → ∀ d e, 5*d = 5*e →
    fixed (differences u t) d + fixed (differences v t) d =
      fixed (differences u t) e + fixed (differences v t) e := by
  have he (t : ZMod 24) (ht : t ≠ 0) (w : Word q) (a : Digit q) :
      level w t a = fixed (differences w t) a := by
    rw [level, show mark t = 0 from ite_eq_right ht, Nat.cast_zero, mul_zero, zero_mul, sub_zero]
    rfl
  constructor
  · intro h t ht d e hg
    have hh := h t d e hg
    simp only [he t ht, ← Nat.cast_add, Nat.cast_inj] at hh
    exact hh
  intro h t d e hg
  by_cases ht : t = 0
  · simp only [ht, level_zero]
  simp only [he t ht, ← Nat.cast_add, h t ht d e hg]

variable [NeZero q]

private def collect (f : Digit q → Digit r) (a : Digit q → ℕ) (b : Digit r) :=
  ∑ d, if f d = b then a d else 0

private theorem Transfer.count (hf : Transfer f) (w : Word q) (b : Digit r) :
    collect f (fixed w) b = fixed (f ∘ w) b := by
  have hm : (∑ d, if f d = b then mark d else 0) = mark b := by
    rw [Finset.sum_eq_single 0]
    · simp only [hf.zero, mark, ite_true, eq_comm (a := (0 : Digit r))]
    · intro d _ hd
      simp [mark, hd]
    simp
  simp only [collect, fixed, ite_add_zero, Finset.sum_add_distrib, hm, number]
  simp only [Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  refine congrArg (· + mark b) (Finset.sum_congr rfl fun i _ => ?_)
  have hh (d : Digit q) : (if f d = b then if w i = d then 1 else 0 else 0 : ℕ) =
      if w i = d then if f d = b then 1 else 0 else 0 := by split_ifs <;> rfl
  simp_rw [hh]
  rw [Fintype.sum_ite_eq]
  rfl

private theorem Transfer.agree (hf : Transfer f) {a : Digit q → ℕ}
    (h : ∀ d e, 5*d = 5*e → a d = a e) {b c : Digit r} (he : 5*b = 5*c) :
    collect f a b = collect f a c := by
  obtain ⟨z, hz, hs⟩ := hf.move b c he
  rw [collect, collect, ← Equiv.sum_comp (Equiv.addRight z)
    (fun d => if f d = c then a d else 0)]
  have hm (x : Digit q) : (Equiv.addRight z) x = x+z := rfl
  have hh (x : Digit q) : a (x+z) = a x := h _ _ (by rw [mul_add, hz, add_zero])
  simp only [hm, hs, hh]

theorem Transfer.complete (hf : Transfer f) (h : Complete u) : Complete (f ∘ u) := by
  intro b c he
  change fixed (f ∘ u) b = fixed (f ∘ u) c
  rw [← hf.count, ← hf.count]
  exact hf.agree h he

theorem Transfer.pooled (hf : Transfer f) (h : Pooled u v)
    (hu : Respects f u) (hv : Respects f v) : Pooled (f ∘ u) (f ∘ v) := by
  refine pooled_iff.mpr ?_
  intro t ht b c he
  have h₁ : differences (f ∘ u) t = f ∘ differences u t := funext fun i => (hu i (i-t)).symm
  have h₂ : differences (f ∘ v) t = f ∘ differences v t := funext fun i => (hv i (i-t)).symm
  have hs (x : Digit r) (a b : Digit q → ℕ) :
      collect f a x + collect f b x = collect f (fun d => a d + b d) x := by
    simp only [collect, ite_add_zero, Finset.sum_add_distrib]
  rw [h₁, h₂, ← hf.count, ← hf.count, ← hf.count, ← hf.count, hs, hs]
  exact hf.agree (pooled_iff.mp h t ht) he

end ConductorDescent.Pentagon
