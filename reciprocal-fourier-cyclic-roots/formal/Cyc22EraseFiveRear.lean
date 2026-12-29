module

import Cyc22EraseNarrowAdjacent
import Cyc22EraseFourWave
public import Cyc22EraseFiveFront

public section

/- Recover all four missing pairs by inverse rows at four actual even holes.
   The entries are F_{−d,k}, not F_{d,k}. -/
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Sound
  renaming reduce → residue

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Five
open scoped BigOperators Classical
open RadialBlock
variable {i : Index} {q : ℂ} {z : G → ℂ}

theorem even_rows : ∀ i : Index, (j₀ i).val % 2 = 0 ∧ (j₁ i).val % 2 = 0 ∧
    (j₂ i).val % 2 = 0 ∧ (j₃ i).val % 2 = 0 := by decide

theorem even_entry (hq : IsPrimitiveRoot q 22) {d : G} (even : d.val % 2 = 0) (k : G) :
    coeff q (-d) (other k) = coeff q (-d) k := by
  have e : ∀ d k : G, d.val % 2 = 0 →
      ((-d).val*(other k).val)%22 = ((-d).val*k.val)%22 := by decide
  rw [original_entry,original_entry]
  change q^((-d).val*(other k).val) = q^((-d).val*k.val)
  rw [residue hq ((-d).val*(other k).val),e d k even,← residue hq]

theorem remove_two (g : G → ℂ) (S : Finset G) (x : G)
    (one : x ∈ S) (two : other x ∈ S.erase x) :
    (∑ k ∈ S, g k) =
      g x + (g (other x) + ∑ k ∈ (S.erase x).erase (other x), g k) := by
  calc
    _ = g x + ∑ k ∈ S.erase x, g k := (Finset.add_sum_erase _ _ one).symm
    _ = _ := congrArg (g x + ·) (Finset.add_sum_erase _ _ two).symm

theorem isolate (i : Index) (g : G → ℂ) :
    (∑ k : G, g k) = g (q₀ i) + (g (other (q₀ i)) +
      (g (q₁ i) + (g (other (q₁ i)) +
      (g (q₂ i) + (g (other (q₂ i)) +
      (g (q₃ i) + (g (other (q₃ i)) + ∑ k ∈ rest i, g k))))))) := by
  rw [remove_two g Finset.univ (q₀ i) (Finset.mem_univ _) (remove i).1]
  change g (q₀ i) + (g (other (q₀ i)) + ∑ k ∈ after i, g k) = _
  rw [remove_two g (after i) (q₁ i) (remove i).2.1 (remove i).2.2.1]
  change g (q₀ i) + (g (other (q₀ i)) + (g (q₁ i) +
    (g (other (q₁ i)) + ∑ k ∈ later i, g k))) = _
  rw [remove_two g (later i) (q₂ i) (remove i).2.2.2.1 (remove i).2.2.2.2.1]
  change g (q₀ i) + (g (other (q₀ i)) + (g (q₁ i) +
    (g (other (q₁ i)) + (g (q₂ i) + (g (other (q₂ i)) + ∑ k ∈ stage i, g k))))) = _
  rw [remove_two g (stage i) (q₃ i) (remove i).2.2.2.2.2.1 (remove i).2.2.2.2.2.2]; rfl

/-- Scaled sum of wave values at the two opposite lifts. -/
@[expose] def sumY (i : Index) (q : ℂ) (z : G → ℂ) (k : G) : ℂ :=
  factor i q * (wave q z k + wave q z (other k))

theorem tail_read (hq : IsPrimitiveRoot q 22) (hz : Heavy i q z)
    {d : G} (hd : d ∉ V i) (even : d.val % 2 = 0) :
    (complex i q).tailRow i d =
      coeff q (-d) (q₀ i) * sumY i q z (q₀ i) +
      coeff q (-d) (q₁ i) * sumY i q z (q₁ i) +
      coeff q (-d) (q₂ i) * sumY i q z (q₂ i) +
      coeff q (-d) (q₃ i) * sumY i q z (q₃ i) := by
  let s := complex i q
  let g := fun k => coeff q (-d) k * wave q z k
  have total : g (q₀ i) + (g (other (q₀ i)) +
      (g (q₁ i) + (g (other (q₁ i)) +
      (g (q₂ i) + (g (other (q₂ i)) +
      (g (q₃ i) + (g (other (q₃ i)) + ∑ k ∈ rest i, g k))))))) = z d * 22 :=
    (isolate i g).symm.trans (Narrow.back hq z d)
  have paired (k : G) : g (other k) = coeff q (-d) k * wave q z (other k) :=
    congrArg (fun v => v * wave q z (other k)) (even_entry hq even k)
  rw [paired (q₀ i),paired (q₁ i),paired (q₂ i),paired (q₃ i)] at total
  have weighted : (∑ k ∈ rest i, s.m (-d) k * s.knownY i k) =
      factor i q * ∑ k ∈ rest i, g k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    change coeff q (-d) k * (complex i q).knownY i k =
      factor i q * (coeff q (-d) k * wave q z k)
    rw [knownY_read hq hz hk]
    ring
  unfold Data.tailRow
  rw [readV hz (Finset.mem_compl.mpr hd)]
  change 22 * (s.front i).det * (s.D i * z d) -
    (∑ k ∈ rest i, s.m (-d) k * s.knownY i k) = _
  have clear : 22 * (s.front i).det * (s.D i * z d) =
      factor i q * (z d * 22) := by
    change 22 * (s.front i).det * (s.D i * z d) = ((s.front i).det * s.D i) * (z d * 22)
    ring
  rw [weighted,clear,← total]
  unfold sumY
  have eq (k : G) : g k = coeff q (-d) k * wave q z k := rfl
  rw [eq (q₀ i),eq (q₁ i),eq (q₂ i),eq (q₃ i)]
  ring

theorem Z_read (hq : IsPrimitiveRoot q 22) (hz : Heavy i q z) (k : G) :
    (complex i q).Z i k =
      2 * ((complex i q).rear i).det * factor i q * wave q z k := by
  let s := complex i q
  have solved := (s.rear i).solves
    (u := sumY i q z (q₀ i)) (v := sumY i q z (q₁ i))
    (w := sumY i q z (q₂ i)) (t := sumY i q z (q₃ i))
    (tail_read hq hz (holes i).1 (even_rows i).1)
    (tail_read hq hz (holes i).2.1 (even_rows i).2.1)
    (tail_read hq hz (holes i).2.2.1 (even_rows i).2.2.1)
    (tail_read hq hz (holes i).2.2.2 (even_rows i).2.2.2)
  have c₀ : (complex i q).sum₀ i =
      ((complex i q).rear i).det * sumY i q z (q₀ i) := solved.1
  have c₁ : (complex i q).sum₁ i =
      ((complex i q).rear i).det * sumY i q z (q₁ i) := solved.2.1
  have c₂ : (complex i q).sum₂ i =
      ((complex i q).rear i).det * sumY i q z (q₂ i) := solved.2.2.1
  have c₃ : (complex i q).sum₃ i =
      ((complex i q).rear i).det * sumY i q z (q₃ i) := solved.2.2.2
  unfold Data.Z
  by_cases a : k = q₀ i
  · rw [ite_eq_left a,a,c₀,diff_read hq hz,sumY]
    ring
  rw [ite_eq_right a]
  by_cases b : k = other (q₀ i)
  · rw [ite_eq_left b,b,c₀,diff_read hq hz,sumY]
    ring
  rw [ite_eq_right b]
  by_cases c : k = q₁ i
  · rw [ite_eq_left c,c,c₁,diff_read hq hz,sumY]
    ring
  rw [ite_eq_right c]
  by_cases d : k = other (q₁ i)
  · rw [ite_eq_left d,d,c₁,diff_read hq hz,sumY]
    ring
  rw [ite_eq_right d]
  by_cases e : k = q₂ i
  · rw [ite_eq_left e,e,c₂,diff_read hq hz,sumY]
    ring
  rw [ite_eq_right e]
  by_cases f : k = other (q₂ i)
  · rw [ite_eq_left f,f,c₂,diff_read hq hz,sumY]
    ring
  rw [ite_eq_right f]
  by_cases g : k = q₃ i
  · rw [ite_eq_left g,g,c₃,diff_read hq hz,sumY]
    ring
  rw [ite_eq_right g]
  by_cases l : k = other (q₃ i)
  · rw [ite_eq_left l,l,c₃,diff_read hq hz,sumY]
    ring
  rw [ite_eq_right l,knownY_read hq hz (full i k a b c d e f g l)]
  ring

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Five
end
