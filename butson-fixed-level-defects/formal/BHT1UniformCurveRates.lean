module

public import BHT1CurveReadback
public import BHT1OrdinaryIndex

public section

/- One physical witness before either universal anchor quantifier.
   Neither coefficient is obtained by exchanging ∀ with ∃. -/
namespace Butson.TensorScale.Literal

open Butson.SheetMeasure.Physical (Balanced)

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

omit [Nonempty I] in
theorem transfer_sharp {H : Matrix I I ℂ} {a d : ∀ r : ℕ, Fin r → I}
    {c g : ℕ} {b : ℝ}
    (hr : primed Complex.ofRealHom H a = primed Complex.ofRealHom H d)
    (hq : primed (Rat.castHom ℂ) H a = primed (Rat.castHom ℂ) H d)
    (ha : Sharp H a c g b) : Sharp H d c g b := by
  unfold Sharp at ha ⊢
  rw [hr, hq] at ha
  exact ha

theorem uniform_curve_rates {q : ℕ} [NeZero q] {ξ : ℂ} (H : Matrix I I ℂ)
    (hz : IsPrimitiveRoot ξ q) (ht : ∀ i j, H i j ^ q = 1)
    (h : Balanced H) (hn : 2 ≤ Fintype.card I) :
    let A := action H hz ht h
    let C := cyclic H hz ht h
    let c := Curve.dimension (Set.range (A.comp C.subtype))
    let g := Curve.dimension (Set.range A)
    ∃ b : ℝ, 0 < b ∧
      (∀ a : (∀ r : ℕ, Fin r → I × I), Sharp (pair H) a c g b) ∧
      ((Set.range fun x => (A x).det).Finite →
        ∀ d : (∀ r : ℕ, Fin r → I), Sharp H d c g ((2 : ℝ)^delta c g * b)) := by
  let o := Classical.choice (inferInstance : Nonempty I)
  let a₀ : ∀ r : ℕ, Fin r → I × I := fun _ _ => (o,o)
  let d₀ : ∀ r : ℕ, Fin r → I := fun _ _ => o
  have start := physical_rates H hz ht h hn a₀ d₀
  have dims := physical_curve_dimensions H hz ht h
  dsimp only at start ⊢
  rw [dims.1, dims.2] at start
  obtain ⟨b, positive, hp, hd⟩ := start
  refine ⟨b, positive, ?_, ?_⟩
  · intro a
    exact transfer_sharp
      ((paired_cut Complex.ofRealHom h a₀).trans (paired_cut Complex.ofRealHom h a).symm)
      ((paired_cut (Rat.castHom ℂ) h a₀).trans (paired_cut (Rat.castHom ℂ) h a).symm) hp
  · intro finite d
    exact transfer_sharp (anchor_free Complex.ofRealHom h d₀ d)
      (anchor_free (Rat.castHom ℂ) h d₀ d) (hd finite)

end Butson.TensorScale.Literal
