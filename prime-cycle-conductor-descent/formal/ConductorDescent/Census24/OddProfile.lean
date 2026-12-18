module

public import ConductorDescent.Applications.CensusVariants
public import ConductorDescent.Applications.PentagonFrames
import Mathlib.Algebra.Field.ZMod

/-!
# The projected parity column

A row is aligned if some translate has three copies of each nonzero
projected digit and no zero on the odd sites. The moves of the
fifth-root census preserve alignment.
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

/-- The required odd column on a projected word. -/
@[expose]
def Profile (w : Census.Word) : Prop :=
  ∀ d : ZMod 5, columns (q := 1) 2 w 1 d = if d = 0 then 0 else 3

instance (w : Census.Word) : Decidable (Profile w) := by
  unfold Profile
  infer_instance

/-- One of the two parity columns has the required profile. -/
@[expose]
def Aligned (w : Census.Word) : Prop := ∃ u, Profile (Census.shift u w)

variable {w : Census.Word} {p r : Census.Words}

theorem Profile.aligned (h : Profile w) : Aligned w :=
  ⟨0,by simpa only [Profile, columns, Census.shift, add_zero] using h⟩

theorem Aligned.shift (h : Aligned w) (t : ZMod 24) :
    Aligned (Census.shift t w) := by
  obtain ⟨u,hu⟩ := h
  refine ⟨u-t,?_⟩
  have he : Census.shift (u-t) (Census.shift t w) = Census.shift u w := by
    funext i
    rw [Census.shift, Census.shift, Census.shift, add_assoc, sub_add_cancel]
  rwa [he]

private theorem Profile.pre (h : Profile w) (e : Equiv.Perm (ZMod 24))
    (he : ∀ i, (↑(e i).val : ZMod 2) = ↑i.val) : Profile (w ∘ e) := by
  intro d
  rw [← h d, columns, columns, ← Equiv.sum_comp e
    (fun i => if (i.val : ZMod 2) = 1 then if w i = d then 1 else 0 else 0)]
  simp only [he, Function.comp_apply]

theorem Aligned.dilate (h : Aligned w) {m : ZMod 24} (hm : m*m = 1) :
    Aligned fun i => w (m*i) := by
  obtain ⟨u,hu⟩ := h
  have hi : Function.Involutive (m * ·) := fun i => by
    change m*(m*i) = i
    rw [← mul_assoc, hm, one_mul]
  have he : ∀ i : ZMod 24, (↑(m*i).val : ZMod 2) = ↑i.val :=
    (by decide +kernel : ∀ x : ZMod 24, x*x = 1 →
      ∀ i : ZMod 24, (↑(x*i).val : ZMod 2) = ↑i.val) m hm
  refine ⟨m*u,?_⟩
  convert hu.pre hi.toPerm he using 1
  funext i
  change w (m*(i+m*u)) = w (m*i+u)
  rw [mul_add, ← mul_assoc, hm, one_mul]

private theorem Profile.scale (h : Profile w) {k : ZMod 5} (hk : k ≠ 0) :
    Profile fun i => k*w i := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  intro d
  obtain ⟨e,rfl⟩ := Finite.surjective_of_injective (mul_right_injective₀ hk) d
  simpa only [columns, mul_right_inj' hk, mul_eq_zero, hk, false_or] using h e

theorem Aligned.scale (h : Aligned w) {k : ZMod 5} (hk : k ≠ 0) :
    Aligned fun i => k*w i := by
  obtain ⟨u,hu⟩ := h
  exact ⟨u,hu.scale hk⟩

theorem Aligned.adjoint (h : Aligned w) : Aligned (Census.adjoint w) := by
  obtain ⟨u,hu⟩ := h
  have he : ∀ i : ZMod 24, (↑(-i).val : ZMod 2) = ↑i.val := by decide
  have ht := (hu.pre (Equiv.neg _) he).scale (by decide : (-1 : ZMod 5) ≠ 0)
  refine ⟨-u,?_⟩
  simpa only [Profile, columns, Census.shift, Census.adjoint, neg_add, neg_neg,
    Function.comp_apply,
    Equiv.neg_apply, neg_one_mul] using ht

theorem aligned_reaches (h : Aligned p.1 ∧ Aligned p.2) (e : Census.Reaches p r) :
    Aligned r.1 ∧ Aligned r.2 := by
  induction e with
  | start => exact h
  | translate _ u v ih => exact ⟨ih.1.shift u,ih.2.shift v⟩
  | dilate _ hm ih => exact ⟨ih.1.dilate hm,ih.2.dilate hm⟩
  | scale _ hk ih => exact ⟨ih.1.scale hk,ih.2.scale hk⟩
  | first _ ih => exact ⟨ih.1.adjoint,ih.2⟩
  | second _ ih => exact ⟨ih.1,ih.2.adjoint⟩
  | swap _ ih => exact ih.symm

end ConductorDescent.Census24.OddLabels
