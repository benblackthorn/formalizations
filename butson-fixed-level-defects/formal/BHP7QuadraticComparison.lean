module

public import BHP7QuadraticActual
import BHP7RawAdverse
import BHP7FirstFactor
import BHP7LiteralReadout

public section

/- Type comparison only. The positive master remains Six.literal_readout.
   Its numerical gap is on the marked ranks; the statement uses full ranks. -/
noncomputable section

namespace BHP7Quadratic
open Butson.EightGap Butson.EightGap.Spin
open Butson.LinearDephase BHP3Rect

variable {m : ℕ}

private theorem product_read (K : Matrix (Fin m) (Fin m) ℝ) :
    product K = Digits.Six.NoCut.product K := by
  unfold product
  rw [six_read]; rfl

private theorem full_read {F : Type} [Field F] (σ : F →+* ℂ)
    (A : Matrix (Axis m) (Axis m) ℂ) :
    full σ A = Module.finrank F (Numbered.rows σ A) := by
  have h : equations σ A = (Numbered.rows σ A : Set (Matrix (Axis m) (Axis m) F)) := rfl
  rw [full, h, Submodule.span_eq]

private theorem marked_read {F : Type} [Field F] (σ : F →+* ℂ)
    (A : Matrix (Axis m) (Axis m) ℂ) (a : Axis m) :
    marked σ A a = Module.finrank F ↥(Numbered.rows σ A ⊓ anchored F a) := by
  let T := Numbered.rows σ A ⊓ anchored F a
  have h : {X : Matrix (Axis m) (Axis m) F |
      X ∈ equations σ A ∧ (∀ i, X i a = 0) ∧ ∀ j, X a j = 0} = (T : Set _) := rfl
  rw [marked, h, Submodule.span_eq]

private theorem at_label [Nonempty (Fin m)] (K : Matrix (Fin m) (Fin m) ℝ)
    (hk : RealHadamard K) (a : Axis m) : conclusion K a := by
  have t := Digits.Six.literal_readout.1 K hk
  have d := t.2.2 a
  have v := Digits.Six.NoCut.raw_vs_marked K hk a
  have n := t.2.1
  have e := d.1
  have j := d.2.1
  rw [Fintype.card_fin] at n e j
  have g : Fintype.card (Axis m)^2 = 12 *
      ((Digits.Six.NoCut.raw K).1 - (Digits.Six.NoCut.raw K).2) := by
    rw [v.2.2.2.2.1]
    exact d.2.2.1.symm
  dsimp only [conclusion]
  rw [product_read,marked_read,marked_read,full_read,full_read]
  exact ⟨t.1,n,e,j,g⟩

theorem comparison : statement := by
  unfold statement
  constructor
  · intro m hm K h
    let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
    exact at_label K ((signs K).mp h) (⟨0,hm⟩,0)
  · intro r
    have h := (Digits.Six.literal_readout.2 r).1
    exact ⟨dyadic r,(signs _).mpr h,at_label (dyadic r) h (0,0)⟩

end BHP7Quadratic
