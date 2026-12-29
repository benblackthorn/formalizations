module

public import Order25LinesEntries
import Order25LinesRecognition
import Order25LinesReach

/-! Relate reachability of labelled charts to ordinary equivalence of their complex matrices.
-/

public section

namespace LegendrePairs.Order25.Lines

variable {H G : Square} {B C : Chart}

/-- Compare two actual arrays through any two successful readings.
    Complex row and column phases are unrestricted unit scalars. -/
theorem physical_reach (hB : Decodes H B) (hC : Decodes G C) :
    PhysicalOrd H G ↔ Reach B C := by
  obtain ⟨R,S,a,b,hB⟩ := hB
  obtain ⟨U,V,c,d,hC⟩ := hC
  rw [← ordinary_iff_reach B C]
  constructor
  · rintro ⟨P,Q,α,β,_,_,hg⟩
    let r := (U.trans P).trans R.symm
    let s := (V.trans Q).trans S.symm
    let X : Expo := fun i j => A B (r i) (s j) + a (r i) + b (s j)
    let Y : Expo := fun i j => A C i j + c i + d j
    have he (i j : Axis) : tone (Y i j) = tone (X i j)*α (U i)*β (V j) := by
      unfold X Y
      rw [← hC i j,← hB (r i) (s j)]
      simpa only [r,s,Equiv.trans_apply,Equiv.apply_symm_apply] using hg (U i) (V j)
    obtain ⟨e,f,h⟩ := gain_split (X := X) (Y := Y)
      (a := fun i => α (U i)) (b := fun j => β (V j)) he
    refine ⟨r,s,(fun i => a (r i)+e i-c i),(fun j => b (s j)+f j-d j),?_⟩
    intro i j
    calc
      _ = Y i j - c i - d j := by unfold Y; ring
      _ = _ := by rw [h i j]; unfold X; ring
  · rintro ⟨r,s,e,f,h⟩
    let P := (U.symm.trans r).trans R
    let Q := (V.symm.trans s).trans S
    let α := fun i => tone (e (U.symm i)+c (U.symm i)-a (r (U.symm i)))
    let β := fun j => tone (f (V.symm j)+d (V.symm j)-b (s (V.symm j)))
    refine ⟨P,Q,α,β,(fun i => tone_unit _),(fun j => tone_unit _),?_⟩
    intro x y
    obtain ⟨i,rfl⟩ := U.surjective x
    obtain ⟨j,rfl⟩ := V.surjective y
    simp only [P,Q,α,β,Equiv.trans_apply,Equiv.symm_apply_apply,hB,hC]
    rw [← tone_add,← tone_add,h i j]
    exact congrArg tone (by ring)

/-- Each of the two physical inputs is first recognized from its own
    alphabet, Gram and nonidentity multiplier. No chosen chart is assumed. -/
theorem physical_comparison (H G : Square)
    (hh : Butson H ∧ RowArm H) (hg : Butson G ∧ RowArm G) :
    ∃ B C : Chart, Decodes H B ∧ Decodes G C ∧ (PhysicalOrd H G ↔ Reach B C) := by
  obtain ⟨B,hB⟩ := (row_arm_iff H).mp hh
  obtain ⟨C,hC⟩ := (row_arm_iff G).mp hg
  exact ⟨B,C,hB,hC,physical_reach hB hC⟩

end LegendrePairs.Order25.Lines
