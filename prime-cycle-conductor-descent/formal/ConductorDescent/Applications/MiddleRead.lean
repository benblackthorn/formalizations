module

public import ConductorDescent.Applications.MiddleWord
public import ConductorDescent.Applications.MiddleMatrix

/-!
# Reading the augmented columns

For one of the subsets, the packed products are the
coefficient word and the known term. The selected sites
describe the prescribed parity class.
-/

public section

namespace ConductorDescent.MiddleMasks

open Motion DigitCheck

/-- The two chosen indicator words agree with their site masks.
The other middle level vanishes on the selected class. -/
structure Input (M A : ℕ → Bool) (X P Q : ResidueWord) : Prop where
  part : ∀ i < 29, A i = true → M i = true
  fixed : ∀ i < 29, X (time i) = if M i then 1 else 0
  middle : ∀ i < 29, P (time i) = if A i then 1 else 0
  outside : ∀ i < 29, M i = true → Q (time i) = 0
  law : Steady X P Q

variable {M A : ℕ → Bool} {k r p w : ℕ} {m s : Track} {X P Q : ResidueWord}

theorem Input.choice (h : Input M A X P Q) (hk : Solo.count M 29 = k)
    (hr : Solo.count A 29 = r) :
    ∃ p < Solo.weightCard k r,
      Reads p (MiddleMasks.fixed M (Solo.weightCard k r)) X ∧ Reads p (picked M k r) P := by
  have he := Solo.coverage h.part
  rw [hk, hr] at he
  obtain ⟨p, hp, he⟩ := he
  refine ⟨p, hp, ?_, ?_⟩
  · intro i hi
    rw [MiddleMasks.fixed, OddCatalog.small_eq, h.fixed i hi]
    cases M i
    · exact at_blank _
    simp only [ite_true, at_mark, mask_bit hp]
  intro i hi
  rw [picked, OddCatalog.small_eq, h.middle i hi]
  cases hm : M i
  · have ha : A i ≠ true := fun ha => Bool.false_ne_true (hm.symm.trans (h.part i hi ha))
    rw [ite_eq_right ha]
    exact at_blank _
  rw [ite_eq_left rfl, at_mark, he _ hi hm]

theorem Reads.products (hp : p < w) (hx : Reads p m X) (hs : Reads p s P) :
    Reads p (linear w m s) (slope X P) ∧ Reads p (offset w m s) (bias X P) := by
  have ht := (Reads.mul hp hs hx.rev).add (Reads.mul hp hx hs.rev)
  have hc := Reads.mul hp hs hs.rev
  have hh := hc.sub ht
  exact ⟨Reads.mul hp hh hs.rev,
    (Reads.mul hp hh ht).add (Reads.mul hp (Reads.mul hp hx hx.rev) hc)⟩

end ConductorDescent.MiddleMasks
