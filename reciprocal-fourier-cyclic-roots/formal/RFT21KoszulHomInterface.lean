module

public import RFT21KoszulCubeInterface
import Mathlib.Tactic.Ring

public section

/- Coordinates are in the literal base ring. Opposite signs on the
   high bit are essential: the mixed h and d terms must cancel. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Koszul

variable {R : Type*} [CommRing R] {n : ℕ}

theorem square (f : Fin n → R) (z : Chain R n) : diff f (diff f z) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply pair_ext
    · simp only [diff_lo,diff_hi,map_add,map_smul,ih,smul_neg,zero_add,
        add_neg_cancel,map_zero]
    · simp only [diff_hi,map_neg,ih,neg_zero,map_zero]

theorem contraction (f a : Fin n → R) (z : Chain R n) :
    diff f (hom a z) + hom a (diff f z) = dot f a • z := by
  induction n with
  | zero =>
    change (0 : Chain R 0) + 0 = (0 : R) • z
    rw [zero_smul,zero_add]
  | succ n ih =>
    apply pair_ext
    · simp only [map_add,map_smul,diff_lo,hom_lo,hom_hi]
      rw [dot,add_smul,← ih (tail f) (tail a) (lo z)]
      funext i
      simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
      ring
    · simp only [map_add,map_smul,map_sub,map_neg,diff_hi,diff_lo,hom_hi]
      rw [dot,add_smul,← ih (tail f) (tail a) (hi z)]
      funext i
      simp only [Pi.add_apply,Pi.smul_apply,Pi.neg_apply,Pi.sub_apply,smul_eq_mul]
      ring

end Koszul
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
end
