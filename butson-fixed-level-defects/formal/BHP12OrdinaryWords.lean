module

public import BHP12OrdinaryPull
public import BHP12CoupledFrame
public import Mathlib.Data.Matrix.Mul

public section

/- A physical word equality iff equality of the actual mode maps.
   The same Fourier frame works at every ordered tuple. -/
noncomputable section

namespace Butson.DirectionLaw.Optimizer.Monomial
open Modes Modes.Quintic
open Butson.DirectionLaw.Exceptional (Slot)
open Butson.DirectionLaw.Exceptional.Words (Letter)

/-- Ordered product of normalized twisted rectangle operators for the given word. -/
def product (π : Family 5) : List Letter → Matrix (Cell 5) (Cell 5) ℂ
  | [] => 1
  | w :: ws => part π (physicalUnit w) * product π ws

theorem on_word (π : Family 5) (xs : List Letter) (z : Address) :
    (product π xs).mulVec (mode z) = mode (word π xs z) := by
  induction xs with
  | nil =>
    change (1 : Matrix (Cell 5) (Cell 5) ℂ).mulVec (mode z) = mode z
    rw [Matrix.one_mulVec]
  | cons w ws ih =>
    change (part π (physicalUnit w) * product π ws).mulVec (mode z) =
      mode (act π (physicalUnit w) (word π ws z))
    rw [← Matrix.mulVec_mulVec,ih]
    exact on_mode π (physicalUnit w) (word π ws z)

private theorem distinguish (x y : Slot) (h : slotAtom x = slotAtom y) : x = y := by
  have ht : frame (Pi.single x 1) = frame (Pi.single y 1) :=
    (frame_single x).trans (h.trans (frame_single y).symm)
  have e := congrFun (frame.injective ht) x
  by_contra he
  simp [he] at e

theorem equality (π : Family 5) (xs ys : List Letter) :
    word π xs = word π ys ↔ product π xs = product π ys := by
  constructor
  · intro h
    have e : product π xs * synth = product π ys * synth := by
      apply Matrix.ext
      intro i z
      change (product π xs).mulVec (mode z) i = (product π ys).mulVec (mode z) i
      exact congrFun ((on_word π xs z).trans ((congrArg mode (congrFun h z)).trans
        (on_word π ys z).symm)) i
    calc
      product π xs = product π xs * (synth * analyse) := by rw [synth_analyse,Matrix.mul_one]
      _ = product π ys * (synth * analyse) := by rw [← Matrix.mul_assoc,e,Matrix.mul_assoc]
      _ = product π ys := by rw [synth_analyse,Matrix.mul_one]
  · intro h
    funext z
    have e : mode (word π xs z) = mode (word π ys z) := by
      rw [← on_word,← on_word,h]
    exact distinguish (word π xs z) (word π ys z) e

theorem transported {π τ : Family 5} (h : Ordinary (board π) (board τ)) :
    ∃ P : Equiv.Perm (Cell 5), ∀ (xs : List Letter) (i j : Cell 5),
      product τ xs i j = product π xs (P i) (P j) := by
  obtain ⟨P,hP⟩ := rectangular h
  refine ⟨P,?_⟩
  intro xs
  induction xs with
  | nil =>
    intro i j
    simp only [product,Matrix.one_apply]
    by_cases e : i=j
    · subst j; simp
    · rw [ite_eq_right e,ite_eq_right (P.injective.ne e)]
  | cons w ws ih =>
    intro i j
    rw [product,product,Matrix.mul_apply,Matrix.mul_apply]
    trans ∑ z : Cell 5, part π (physicalUnit w) (P i) (P z) * product π ws (P z) (P j)
    · simp only [hP,ih]
    · exact Equiv.sum_comp P (fun z => part π (physicalUnit w) (P i) z * product π ws z (P j))

theorem same_words {π τ : Family 5} (h : Ordinary (board π) (board τ))
    (xs ys : List Letter) :
    word π xs = word π ys ↔ word τ xs = word τ ys := by
  obtain ⟨P,hP⟩ := transported h
  rw [equality π,equality τ]
  constructor
  · intro e
    apply Matrix.ext
    intro i j
    rw [hP,hP,e]
  · intro e
    apply Matrix.ext
    intro i j
    obtain ⟨x,rfl⟩ := P.surjective i
    obtain ⟨y,rfl⟩ := P.surjective j
    rw [← hP,← hP,e]

end Butson.DirectionLaw.Optimizer.Monomial
