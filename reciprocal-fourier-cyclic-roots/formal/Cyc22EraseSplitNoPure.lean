module

public import Cyc22EraseSplitIsolator
import Cyc22EraseFlagsAddress

public section

/- No-coloops is used exactly to kill the constructed isolator.
   A time isolator for Fx becomes a frequency isolator for x. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split
open scoped BigOperators Classical

variable {q : ℂ} {A V : Finset G} {x : G → ℂ}

theorem not_time (law : Law (primal q) x) : ¬ Isolates q x := by
  rintro ⟨i,v,hz,nz,rest,allf⟩
  apply nz
  apply law.2 (.inl i) hz v
  intro e he ne
  rcases e with t | j
  · exact rest t he (fun eqn => ne (congrArg Sum.inl eqn))
  · exact allf j he

theorem not_frequency (hq : IsPrimitiveRoot q 22) (law : Law (primal q) x) :
    ¬ Isolates q (fwd q x) := by
  rintro ⟨i,v,hz,nz,rest,allf⟩
  have kill : fwd q (reflected q v) i = 0 := by
    apply law.2 (.inr i) hz (reflected q v)
    intro e he ne
    rcases e with t | j
    · have z : fwd q (fwd q x) (-t) = 0 := (twice hq x (-t)).mpr (by
        rw [neg_neg]; exact he)
      change reflected q v t = 0
      rw [reflected,allf (-t) z,zero_div]
    · change fwd q (reflected q v) j = 0
      rw [wave_inverse hq]
      exact rest j he (fun eqn => ne (congrArg Sum.inr eqn))
  rw [wave_inverse hq] at kill
  exact nz kill

theorem sizes (law : Law (primal q) x)
    (one : ExactSupport x V) (two : ExactSupport (wave q x) Aᶜ) :
    V.card = (Aᶜ).card := by
  have c1 : V = (timeZeros (primal q x))ᶜ := by
    ext i
    rw [Finset.mem_compl]
    exact (one i).symm.trans (not_congr (row_yes q x i)).symm
  have c2 : Aᶜ = (frequencyZeros (primal q x))ᶜ := by
    rw [← wave_read] at two
    ext j
    rw [← two j]
    rw [Finset.mem_compl,frequencyZeros,Finset.mem_filter,and_iff_right (Finset.mem_univ _)]
    rfl
  rw [c1,c2,Finset.card_compl,Finset.card_compl,law.1]

theorem mixed_small (hq : IsPrimitiveRoot q 22) (nx : x ≠ 0)
    (law : Law (primal q) x) (size : V.card < 11)
    (one : ExactSupport x V) (two : ExactSupport (wave q x) Aᶜ) :
    (∀ b : Bool, 0 < (layer V b).card) ∧
    (∀ b : Bool, 0 < (layer Aᶜ b).card) := by
  have ny : fwd q x ≠ 0 := by
    intro bad
    apply nx
    rw [← wave_reverse hq x,bad]
    funext i
    simp [reflected,fwd]
  have sz : (Aᶜ).card < 11 := by rw [← sizes (A := A) law one two]; exact size
  obtain ⟨oy,back⟩ := across_support (A := A) hq one two
  constructor
  · intro b
    by_contra miss
    exact not_time law (isolate (A := A) hq nx size one two b miss)
  · intro b
    by_contra miss
    exact not_frequency hq law
      (isolate (A := freqZeros V) hq ny sz oy back b miss)

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split
end
