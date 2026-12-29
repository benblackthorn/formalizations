module

public import Cyc22ErasePower

public section

/- Evaluate the two positive waves with reflection on the middle
   label. Shifting only that label gives the exact scalar test. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving
open scoped BigOperators Classical

variable {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]

variable {q : ℂ}

/-- Permutation of cyclic indices by addition of one. -/
@[expose] def step22 : G ≃ G where
  toFun j := j+1
  invFun j := j-1
  left_inv j := by simp
  right_inv j := by simp

theorem phase_shift (hq : IsPrimitiveRoot q 22) (i l j : G) :
    q^i.val * (phase q i j * phase q (-j) l) =
      q^l.val * (phase q i (j+1) * phase q (-(j+1)) l) := by
  have back : phase q (-(j+1)) l * q^l.val = phase q (-j) l := by
    have neg : -(j+1)+1 = -j := by ring
    rw [← phase_first q l,← phase_plus hq,neg]
  rw [phase_swap q i j,phase_swap q i (j+1),phase_plus hq j 1 i,phase_first,← back]
  ring

theorem orthogonal (hq : IsPrimitiveRoot q 22) (i l : G) :
    (∑ j : G, phase q i j * phase q (-j) l) = if i = l then 22 else 0 := by
  by_cases same : i = l
  · subst l
    rw [ite_eq_left rfl]
    have each (j : G) : phase q i j * phase q (-j) i = 1 := by
      rw [phase_swap q i j,← phase_plus hq,add_neg_cancel,phase_origin]
    have gc : Fintype.card G = 22 := ZMod.card 22
    simp only [each,Finset.sum_const,Finset.card_univ,gc,nsmul_eq_mul,mul_one]; simp
  · rw [ite_eq_right same]
    let f := fun j : G => phase q i j * phase q (-j) l
    have cancel : q^i.val * (∑ j, f j) = q^l.val * (∑ j, f j) := by
      rw [Finset.mul_sum,Finset.mul_sum]
      exact Fintype.sum_equiv step22 (fun j => q^i.val*f j) (fun j => q^l.val*f j)
        (fun j => phase_shift hq i l j)
    by_contra nz
    exact same (power_label hq i l (mul_right_cancel₀ nz cancel))

end Cyc22.LengthInterface.Erasure.Moving
end
