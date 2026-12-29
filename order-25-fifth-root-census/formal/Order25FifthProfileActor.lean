module

public import Order25FifthProfileQuot
import Order25FifthProfileChart
import Order25LinesActor
import Mathlib.Algebra.Field.ZMod

public section

/- Both actual inverse pullbacks. The inverse key is q⁻¹k−q⁻¹e;
   no independent fibre permutations are substituted. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.ProfileData

open scoped Classical
open LegendrePairs.Order25.Lines.Orbit (Same Align Residual same_pull)

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

/-- Invert both the row permutation and the affine change of fibre. -/
def undo (g : Actor) : Actor :=
  (g.1.symm,⟨g.2.1.val⁻¹,inv_ne_zero g.2.1.property⟩,-(g.2.1.val⁻¹*g.2.2))

theorem before (g : Actor) (k : F) : key (undo g) (key g k) = k := by
  let q := g.2.1.val
  have n : q ≠ 0 := g.2.1.property
  change q⁻¹*(q*k+g.2.2) + -(q⁻¹*g.2.2) = k
  rw [mul_add,← mul_assoc,inv_mul_cancel₀ n,one_mul]
  ring

theorem after (g : Actor) (k : F) : key g (key (undo g) k) = k := by
  let q := g.2.1.val
  have n : q ≠ 0 := g.2.1.property
  change q*(q⁻¹*k + -(q⁻¹*g.2.2))+g.2.2=k
  have drop (u : F) : q * (q⁻¹ * u) = u := by
    rw [← mul_assoc,mul_inv_cancel₀ n,one_mul]
  rw [mul_add,mul_neg,drop,drop]
  ring

theorem undo_stable {π : Directions} {g : Actor} (a : stabilizes π g) :
    stabilizes π (undo g) := by
  have same : Same (chart (pull g π) 0) (chart π 0) :=
    ⟨a,Residual.refl _ _⟩
  have back : Align (pull (undo g) (pull g π)) (pull (undo g) π) :=
    (same_pull (undo g) same).1
  have e : pull (undo g) (pull g π) = π := by
    funext k
    apply Equiv.ext
    intro s
    change π (key g (key (undo g) k)) (g.1 (g.1.symm s)) = _
    rw [after,g.1.apply_symm_apply]
  rw [e] at back
  exact Align.symm back

theorem rewind (g : Actor) (D : Offsets) : move (undo g) (move g D) = D := by
  funext s k
  change D (g.1 (g.1.symm s)) (key g (key (undo g) k)) = _
  rw [after,g.1.apply_symm_apply]

theorem forward (g : Actor) (D : Offsets) : move g (move (undo g) D) = D := by
  funext s k
  change D (g.1.symm (g.1 s)) (key (undo g) (key g k)) = _
  rw [before,g.1.symm_apply_apply]

/-- The inverse substitution gives the inverse permutation of phase classes. -/
@[expose]
def permutation (π : Directions) (g : Actor) (a : stabilizes π g) : Equiv.Perm (Phases π) where
  toFun := onPages π g a
  invFun := onPages π (undo g) (undo_stable a)
  left_inv x := by
    induction x using Quot.ind with
    | _ D =>
      change page π (move (undo g) (move g D)) = page π D
      rw [rewind]
  right_inv x := by
    induction x using Quot.ind with
    | _ D =>
      change page π (move g (move (undo g) D)) = page π D
      rw [forward]

end LegendrePairs.Order25.FifthCensus.ProfileData
end
