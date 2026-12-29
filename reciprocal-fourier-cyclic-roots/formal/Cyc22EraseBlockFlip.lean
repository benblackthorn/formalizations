module

import Cyc22LiveMove
public import Cyc22EraseReadback

public section

/- Unnormalised positive Fourier transform. One reflection in
   the frequency coordinate is essential on both the heavy and
   light rows. No square roots or Hermitian pairings occur. -/
open Cyc22.LengthInterface.Boundary renaming freq_mem → in_freqZeros

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.RadialBlock
open scoped BigOperators Classical

variable {q : ℂ} {V : Finset G} {w : G → ℂ}

theorem double_at (hq : IsPrimitiveRoot q 22) (z : G → ℂ) (j : G) :
    wave q (wave q z) j = z (-j) * 22 := by
  have e := congrFun (wave_reverse hq z) (-j)
  rw [reflected,neg_neg] at e
  rw [← wave_read q (wave q z),← wave_read q z,← e,
    div_mul_cancel₀ _ (show (22 : ℂ) ≠ 0 by norm_num)]

theorem heavy_slot (hq : IsPrimitiveRoot q 22) (h z : G → ℂ) (j : G) :
    u0 q h j * wave q (wave q z) j = -(wave q h (-j) * z (-j)) := by
  rw [u0,double_at hq]
  calc
    _ = ((-wave q h (-j))/22*22)*z (-j) := by ring
    _ = _ := by rw [div_mul_cancel₀ _ (show (22 : ℂ) ≠ 0 by norm_num)]; ring

theorem heavy_iff (hq : IsPrimitiveRoot q 22) (V : Finset G) (h z : G → ℂ) :
    (∀ j ∈ freqZeros V, u0 q h j * wave q (wave q z) j = -1) ↔
    ∀ i ∈ Vᶜ, wave q h i * z i = 1 := by
  constructor
  · intro row i hi
    have hit : -i ∈ freqZeros V := by
      simpa only [in_freqZeros,neg_neg,Finset.mem_compl] using hi
    have eqn := row (-i) hit
    rw [heavy_slot hq,neg_neg] at eqn
    simpa only [neg_neg] using congrArg (fun t : ℂ => -t) eqn
  · intro row j hj
    have hit : -j ∈ Vᶜ := by simpa only [in_freqZeros,Finset.mem_compl] using hj
    rw [heavy_slot hq,row (-j) hit]

theorem light_sum (hq : IsPrimitiveRoot q 22) (hw : ExactSupport w V)
    (z : G → ℂ) :
    (∑ j ∈ (freqZeros V)ᶜ, wave q (wave q z) j / wave q (wave q w) j) =
    ∑ i ∈ V, z i / w i := by
  let e : G ≃ G := {
    toFun := fun j => -j
    invFun := fun i => -i
    left_inv := fun i => neg_neg i
    right_inv := fun i => neg_neg i }
  have as_all (S : Finset G) (f : G → ℂ) :
      (∑ i ∈ S, f i) = ∑ i : G, if i ∈ S then f i else 0 := by
    have eqn : Finset.univ.filter (fun i : G => i ∈ S) = S := by ext; simp
    rw [← Finset.sum_filter,eqn]
  rw [as_all _ (fun j => wave q (wave q z) j / wave q (wave q w) j),
    as_all V (fun j => z j / w j)]
  apply Fintype.sum_equiv e
  intro j
  change (if j ∈ (freqZeros V)ᶜ then wave q (wave q z) j / wave q (wave q w) j else 0) =
    if -j ∈ V then z (-j) / w (-j) else 0
  have flag : j ∈ (freqZeros V)ᶜ ↔ -j ∈ V := by
    simp only [Finset.mem_compl,in_freqZeros,not_not]
  by_cases mem : -j ∈ V
  · have nz := (hw (-j)).mpr mem
    have both := mul_ne_zero nz (show (22 : ℂ) ≠ 0 by norm_num)
    rw [ite_eq_left (flag.mpr mem),ite_eq_left mem,double_at hq,double_at hq]
    apply mul_right_cancel₀ both
    rw [div_mul_cancel₀ _ both,← mul_assoc,div_mul_cancel₀ _ nz]
  · rw [ite_eq_right (fun hj => mem (flag.mp hj)),ite_eq_right mem]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.RadialBlock
end
