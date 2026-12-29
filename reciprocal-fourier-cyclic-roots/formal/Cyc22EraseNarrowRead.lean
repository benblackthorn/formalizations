module

public import Cyc22EraseNarrowAdjacent

public section

/- Solve the one odd coordinate and the two missing original output coordinates.
   They are physical positions 11 and {1,12}, not three independent key equations. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Narrow
open scoped BigOperators Classical

variable {i : Index} {q : ℂ} {z : G → ℂ}

theorem free_read (hq : IsPrimitiveRoot q 22) (hz : Heavy i q z) :
    (complex i q).free i = 2 * (complex i q).D i * z 11 := by
  let s := complex i q
  have sum : (∑ j ∈ odd, 2 * s.D i * z j) =
      (∑ j ∈ odd, s.other i j) + 2 * s.D i * z 11 := by
    calc
      _ = ∑ j ∈ odd, (s.other i j + if j = 11 then 2 * s.D i * z 11 else 0) := by
        apply Finset.sum_congr rfl
        intro j hj
        by_cases hv : j ∈ V i
        · rw [Data.other,ite_eq_left hv,zero_add]
          have ho : j.val % 2 = 1 := by
            unfold odd at hj
            exact (Finset.mem_filter.mp hj).2
          rcases odd_columns i j ho hv with he|he
          · subst j; rw [hz.1,mul_zero,ite_eq_right (by decide : (1 : G) ≠ 11)]
          · subst j; rw [ite_eq_left rfl]
        · have diff : j ≠ 11 := by
            intro ht
            subst j
            exact hv (anchors i).2.2.2.1
          rw [ite_eq_right diff,add_zero,Data.other,ite_eq_right hv]
          change 2 * s.D i * z j = 2 * (complex i q).v i j
          rw [readV hz (Finset.mem_compl.mpr hv),mul_assoc]
      _ = _ := by rw [Finset.sum_add_distrib]; simp [odd_sides.2]
  have diff := difference hq z (s.D i) 0
  have zero : buddy 0 = 11 := by decide
  simp only [key_zero,one_mul,zero,sum] at diff
  unfold Data.free
  rw [readU hz (anchors i).1,readU hz (anchors i).2.1,← mul_sub]
  change s.D i * (wave q z 0 - wave q z 11) - (∑ j ∈ odd, s.other i j) =
    2 * s.D i * z 11
  rw [← diff]
  ring

theorem odd_read (hq : IsPrimitiveRoot q 22) (hz : Heavy i q z)
    {j : G} (hj : j ∈ odd) :
    (complex i q).b i j = 2 * (complex i q).D i * z j := by
  unfold Data.b Data.other
  by_cases hv : j ∈ V i
  · rw [ite_eq_left hv,zero_add]
    unfold odd at hj
    rcases odd_columns i j (Finset.mem_filter.mp hj).2 hv with he|he
    · subst j; rw [ite_eq_right (by decide : (1 : G) ≠ 11),hz.1,mul_zero]
    · subst j; rw [ite_eq_left rfl,free_read hq hz]
  · have diff : j ≠ 11 := by
      intro ht
      subst j
      exact hv (anchors i).2.2.2.1
    rw [ite_eq_right hv,ite_eq_right diff,add_zero,readV hz (Finset.mem_compl.mpr hv),mul_assoc]

theorem delta_read (hq : IsPrimitiveRoot q 22) (hz : Heavy i q z) (k : G) :
    (complex i q).delta i k =
      (complex i q).D i * (wave q z k - wave q z (buddy k)) := by
  rw [← difference hq]
  unfold Data.delta
  apply Finset.sum_congr rfl
  intro j hj
  change coeff q k j * (complex i q).b i j = _
  rw [odd_read hq hz hj]

theorem rest_read (hq : IsPrimitiveRoot q 22) (hz : Heavy i q z)
    {k : G} (h1 : k ≠ 1) (h12 : k ≠ 12) :
    (complex i q).T i k = (complex i q).D i * wave q z k := by
  unfold Data.T
  by_cases hk : k ∈ A i
  · rw [ite_eq_left hk,readU hz hk]
  · rw [ite_eq_right hk,readU hz (missing i k h1 h12 hk),delta_read hq hz]
    ring

theorem N_read (hq : IsPrimitiveRoot q 22) (hz : Heavy i q z) :
    (complex i q).N i =
      (complex i q).E i * (complex i q).D i * (wave q z 1 + wave q z 12) := by
  let s := complex i q
  let d := hole i
  let g := fun k => coeff q (-d) k * wave q z k
  have total : g 1 + (g 12 + ∑ k ∈ rest, g k) = z d * 22 :=
    (isolate g).symm.trans (back hq z d)
  have weighted : (∑ k ∈ rest, s.m (-d) k * s.T i k) = s.D i * ∑ k ∈ rest, g k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    unfold rest at hk
    have a := Finset.mem_erase.mp hk
    have b := Finset.mem_erase.mp a.2
    change coeff q (-d) k * (complex i q).T i k = s.D i * (coeff q (-d) k * wave q z k)
    rw [rest_read hq hz b.1 a.1]
    change coeff q (-d) k * (s.D i * wave q z k) = _
    ring
  have f1 : g 1 = s.E i * wave q z 1 := rfl
  have f12 : g 12 = s.E i * wave q z 12 :=
    congrArg (fun v => v * wave q z 12) (hole_entry hq i)
  rw [f1,f12] at total
  unfold Data.N
  rw [readV hz (Finset.mem_compl.mpr (anchors i).2.2.2.2.1)]
  change 22 * (s.D i * z d) - (∑ k ∈ rest, s.m (-d) k * s.T i k) =
    s.E i * s.D i * (wave q z 1 + wave q z 12)
  rw [weighted,show 22 * (s.D i * z d) = s.D i * (z d * 22) by ring,← total]
  ring

theorem Z_read (hq : IsPrimitiveRoot q 22) (hz : Heavy i q z) (k : G) :
    (complex i q).Z i k =
      2 * (complex i q).E i * (complex i q).D i * wave q z k := by
  have adj : buddy 1 = 12 := by decide
  unfold Data.Z
  by_cases h1 : k = 1
  · subst k
    rw [ite_eq_left rfl,N_read hq hz,delta_read hq hz,adj]
    ring
  rw [ite_eq_right h1]
  by_cases h12 : k = 12
  · subst k
    rw [ite_eq_left rfl,N_read hq hz,delta_read hq hz,adj]
    ring
  rw [ite_eq_right h12,rest_read hq hz h1 h12]
  ring

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Narrow
end
