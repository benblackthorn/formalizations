module

import Cyc22EraseNarrowAdjacent
public import Cyc22EraseFiveWeights

public section

/- Recover the four unpinned odd inputs from the doubled physical rows. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Five
open scoped BigOperators Classical
variable {i : Index} {q : ℂ} {z : G → ℂ}

theorem difference (hq : IsPrimitiveRoot q 22) (z : G → ℂ) (D : ℂ) (k : G) :
    (∑ j ∈ odd, coeff q k j * (2 * D * z j)) =
      D * (wave q z k - wave q z (other k)) :=
  Narrow.difference hq z D k

theorem known_read (hz : Heavy i q z) {j : G} (hj : j ∈ odd)
    (a : j ≠ i₀ i) (b : j ≠ i₁ i) (c : j ≠ i₂ i) (d : j ≠ i₃ i) :
    (complex i q).known i j = 2 * (complex i q).D i * z j := by
  unfold Data.known
  by_cases hv : j ∈ V i
  · rcases short_cases i j hj hv with ha|hb|hc|hd|hp
    · exact (a ha).elim
    · exact (b hb).elim
    · exact (c hc).elim
    · exact (d hd).elim
    · rw [ite_eq_left hv,hp,hz.1,mul_zero]
  · rw [ite_eq_right hv,readV hz (Finset.mem_compl.mpr hv),mul_assoc]

theorem row_read (hq : IsPrimitiveRoot q 22) (hz : Heavy i q z) {k : G}
    (one : k ∈ A i) (two : other k ∈ A i) :
    (complex i q).row i k =
      coeff q k (i₀ i) * (2 * (complex i q).D i * z (i₀ i)) +
      coeff q k (i₁ i) * (2 * (complex i q).D i * z (i₁ i)) +
      coeff q k (i₂ i) * (2 * (complex i q).D i * z (i₂ i)) +
      coeff q k (i₃ i) * (2 * (complex i q).D i * z (i₃ i)) := by
  let s := complex i q
  let g := fun j => coeff q k j * (2 * s.D i * z j)
  have align : (∑ j ∈ odd, g j) =
      (∑ j ∈ odd, coeff q k j * s.known i j) + g (i₀ i) + g (i₁ i) + g (i₂ i) + g (i₃ i) := by
    calc
      _ = ∑ j ∈ odd, ((((coeff q k j * s.known i j +
          if j = i₀ i then g (i₀ i) else 0) +
          if j = i₁ i then g (i₁ i) else 0) +
          if j = i₂ i then g (i₂ i) else 0) +
          if j = i₃ i then g (i₃ i) else 0) := by
        apply Finset.sum_congr rfl
        intro j hj
        by_cases ha : j = i₀ i
        · subst j
          rw [Data.known,ite_eq_left (selected i).1,ite_eq_left rfl,
            ite_eq_right (distinct i).1,ite_eq_right (distinct i).2.1,
              ite_eq_right (distinct i).2.2.1,
            mul_zero,zero_add,add_zero,add_zero,add_zero]
        rw [ite_eq_right ha,add_zero]
        by_cases hb : j = i₁ i
        · subst j
          rw [Data.known,ite_eq_left (selected i).2.1,ite_eq_left rfl,
            ite_eq_right (distinct i).2.2.2.1,ite_eq_right (distinct i).2.2.2.2.1,
            mul_zero,zero_add,add_zero,add_zero]
        rw [ite_eq_right hb,add_zero]
        by_cases hc : j = i₂ i
        · subst j
          rw [Data.known,ite_eq_left (selected i).2.2.1,ite_eq_left rfl,
            ite_eq_right (distinct i).2.2.2.2.2,mul_zero,zero_add,add_zero]
        rw [ite_eq_right hc,add_zero]
        by_cases hd : j = i₃ i
        · subst j
          rw [Data.known,ite_eq_left (selected i).2.2.2.1,ite_eq_left rfl,mul_zero,zero_add]
        rw [ite_eq_right hd,add_zero]
        exact congrArg (coeff q k j * ·) (known_read hz hj ha hb hc hd).symm
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
          Finset.sum_add_distrib]
        simp [(slots i).1,(slots i).2.1,(slots i).2.2.1,(slots i).2.2.2]
  unfold Data.row
  rw [readU hz one,readU hz two,← mul_sub,← difference hq]
  change (∑ j ∈ odd, g j) - (∑ j ∈ odd, coeff q k j * s.known i j) =
    g (i₀ i) + g (i₁ i) + g (i₂ i) + g (i₃ i)
  rw [align]
  ring

theorem B_read (hq : IsPrimitiveRoot q 22) (hz : Heavy i q z) {j : G} (hj : j ∈ odd) :
    (complex i q).B i j =
      ((complex i q).front i).det * (2 * (complex i q).D i * z j) := by
  let s := complex i q
  have both := (s.front i).solves
    (u := 2 * s.D i * z (i₀ i)) (v := 2 * s.D i * z (i₁ i))
    (w := 2 * s.D i * z (i₂ i)) (t := 2 * s.D i * z (i₃ i))
    (row_read hq hz (doubled i).1 (doubled i).2.1)
    (row_read hq hz (doubled i).2.2.1 (doubled i).2.2.2.1)
    (row_read hq hz (doubled i).2.2.2.2.1 (doubled i).2.2.2.2.2.1)
    (row_read hq hz (doubled i).2.2.2.2.2.2.1 (doubled i).2.2.2.2.2.2.2)
  unfold Data.B
  by_cases ha : j = i₀ i
  · rw [ite_eq_left ha,ha]
    exact both.1
  rw [ite_eq_right ha]
  by_cases hb : j = i₁ i
  · rw [ite_eq_left hb,hb]
    exact both.2.1
  rw [ite_eq_right hb]
  by_cases hc : j = i₂ i
  · rw [ite_eq_left hc,hc]
    exact both.2.2.1
  rw [ite_eq_right hc]
  by_cases hd : j = i₃ i
  · rw [ite_eq_left hd,hd]
    exact both.2.2.2
  rw [ite_eq_right hd,known_read hz hj ha hb hc hd]

/-- Front determinant multiplied by the support product D. -/
@[expose] def factor (i : Index) (q : ℂ) : ℂ :=
  ((complex i q).front i).det * (complex i q).D i

theorem diff_read (hq : IsPrimitiveRoot q 22) (hz : Heavy i q z) (k : G) :
    (complex i q).diff i k =
      factor i q * (wave q z k - wave q z (other k)) := by
  unfold factor
  rw [mul_assoc,← difference hq,Finset.mul_sum]
  unfold Data.diff
  apply Finset.sum_congr rfl
  intro j hj
  change coeff q k j * (complex i q).B i j = _
  rw [B_read hq hz hj]
  ring

theorem knownY_read (hq : IsPrimitiveRoot q 22) (hz : Heavy i q z)
    {k : G} (hk : k ∈ rest i) :
    (complex i q).knownY i k = factor i q * wave q z k := by
  unfold Data.knownY
  by_cases ha : k ∈ A i
  · rw [ite_eq_left ha,readU hz ha,factor,mul_assoc]
  rw [ite_eq_right ha,readU hz (missing i k ha hk),diff_read hq hz,factor]
  ring

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Five
end
