module

public import ConductorDescent.Applications.ArcLeader

/-!
# A matched pair uses the same rotation

The smaller signed key agrees at every common rotation.
If one representative had been rotated farther than the
other, the first would still be on its strict run when the
second is at its minimum.
-/

public section

namespace ConductorDescent.Pentagon.Parity

/-- A rotated, possibly reflected and translated copy. -/
@[expose]
def image (a : ℕ) (u t : Bool) (F : Row) := spin a (shift u t F)

/-- The two rows have the same smaller keys after every common rotation. -/
@[expose]
def Agree (F G : Row) : Prop := ∀ i, lower (spin i F) = lower (spin i G)

variable {F G : Row} {a b : ℕ} {u t v w : Bool}

theorem image_good (a : ℕ) (u t : Bool) (h : Good F) : Good (image a u t F) :=
  good_spin a (good_shift u t h)

theorem agree (hf : Good F) (hg : Good G) (h : Linked F G) : Agree F G :=
  fun i => lower_link (good_spin i hf) (good_spin i hg) (link_spin _ h)

theorem lower_ten (hf : Good F) : lower (spin 10 F) = lower F := by
  simpa [shift, roll_zero, parity_mirror] using lower_shift hf true false

private theorem spin_shift (a : ℕ) (u t : Bool) (F : Row) :
    spin a (shift u t F) = shift u t (spin a F) := by
  rw [shift, shift]
  cases u
  · rfl
  simp only [ite_true, mirror_spin]
  rfl

private theorem forward (i a : ℕ) (u t : Bool) (hf : Good F) :
    lower (spin i (image a u t F)) = lower (spin (i+a) F) := by
  rw [image, spin_add, spin_shift, lower_shift (good_spin _ hf)]

private theorem not_ahead (hf : Leader F) (hg : Leader G) (hb : b < span G)
    (he : Agree (image a u t F) (image b v w G)) : ¬ a < b := by
  intro hl
  have hu := span_le G
  have h₁ := he (20-a)
  have h₂ := he (10-b)
  rw [forward _ _ _ _ hf.good, forward _ _ _ _ hg.good,
    show 20-a+a = 20 by omega, show 20-a+b = 20+(b-a) by omega, ← spin_add 20 (b-a) G,
    spin_period, spin_period] at h₁
  rw [forward _ _ _ _ hf.good, forward _ _ _ _ hg.good,
    show 10-b+b = 10 by omega, lower_ten hg.good] at h₂
  have h₃ := before (F := G) (show 0 < b-a by omega) (by omega)
  rw [← h₁, ← h₂] at h₃
  exact h₃.not_ge (hf.least (10-b+a) (by omega))

theorem aligned (hf : Leader F) (hg : Leader G) (ha : a < span F) (hb : b < span G)
    (he : Agree (image a u t F) (image b v w G)) : a = b :=
  Nat.le_antisymm (Nat.le_of_not_gt (not_ahead hg hf ha (fun i => (he i).symm)))
    (Nat.le_of_not_gt (not_ahead hf hg hb he))

end ConductorDescent.Pentagon.Parity
