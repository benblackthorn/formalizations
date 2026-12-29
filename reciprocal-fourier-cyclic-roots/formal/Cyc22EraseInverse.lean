module

public import Cyc22EraseOrtho
public import Cyc22EraseReturn

public section

/- The actual 22 inverse, with both directions and no use of
   complex conjugation. Only F(reflected v)=v is needed below. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving
open scoped BigOperators Classical

variable {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]

variable {q : ℂ}

theorem middle_sum (hq : IsPrimitiveRoot q 22) (v : G → ℂ) (i : G) :
    (∑ j : G, phase q i j * fwd q v (-j)) = 22*v i := by
  calc
    _ = ∑ j : G, ∑ l : G, (phase q i j * phase q (-j) l)*v l := by
      apply Finset.sum_congr rfl
      intro j _
      change phase q i j * (∑ l, phase q (-j) l * v l) = _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      exact (mul_assoc _ _ _).symm
    _ = ∑ l : G, (∑ j : G, phase q i j * phase q (-j) l)*v l := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = ∑ l : G, if l = i then 22*v i else 0 := by
      apply Finset.sum_congr rfl
      intro l _
      rw [orthogonal hq]
      by_cases e : l = i
      · simp [e]
      · simp [e,Ne.symm e]
    _ = _ := by simp

theorem wave_inverse (hq : IsPrimitiveRoot q 22) (v : G → ℂ) :
    fwd q (reflected q v) = v := by
  funext i
  have nt : (22 : ℂ) ≠ 0 := by norm_num
  apply mul_right_cancel₀ nt
  change (∑ j : G, phase q i j * (fwd q v (-j) / 22)) * 22 = v i * 22
  calc
    _ = ∑ j : G, phase q i j * fwd q v (-j) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_assoc,div_mul_cancel₀ _ nt]
    _ = 22 * v i := middle_sum hq v i
    _ = v i * 22 := mul_comm _ _

theorem wave_reverse (hq : IsPrimitiveRoot q 22) (v : G → ℂ) :
    reflected q (fwd q v) = v := by
  funext i
  have e := middle_sum hq v i
  have e' : fwd q (fwd q v) (-i) = 22*v i := by
    change (∑ j : G, phase q (-i) j * fwd q v j) = _
    rw [← e]
    let r : G ≃ G := ⟨Neg.neg,Neg.neg,neg_neg,neg_neg⟩
    refine Fintype.sum_equiv r (fun j => phase q (-i) j * fwd q v j)
      (fun j => phase q i j * fwd q v (-j)) ?_
    intro j
    change phase q (-i) j * fwd q v j = phase q i (-j) * fwd q v (-(-j))
    rw [neg_neg]
    have scalar : phase q (-i) j = phase q i (-j) := by
      have a : phase q (-i) j * phase q i j = 1 := by
        rw [← phase_plus hq,neg_add_cancel,phase_origin]
      have b : phase q i j * phase q i (-j) = 1 := by
        rw [phase_swap q i j,phase_swap q i (-j),← phase_plus hq,
          add_neg_cancel,phase_origin]
      calc
        _ = phase q (-i) j * (phase q i j * phase q i (-j)) := by rw [b,mul_one]
        _ = _ := by rw [← mul_assoc,a,one_mul]
    rw [scalar]
  have nt : (22 : ℂ) ≠ 0 := by norm_num
  apply mul_right_cancel₀ nt
  rw [reflected,div_mul_cancel₀ _ nt,e',mul_comm]

variable {k : ↥(roster q)} {h w a : G → ℂ}

end Cyc22.LengthInterface.Erasure.Moving
end
