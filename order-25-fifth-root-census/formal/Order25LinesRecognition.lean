module

public import Order25LinesEntries
import Order25LinesMoves
import Order25LinesChartGram
import Order25LinesExtract

/-! A matrix decodes to a chart exactly when it belongs to BH(25,5) and has a row translation.
-/

public section

namespace LegendrePairs.Order25.Lines

variable {H : Square} {B : Chart}

theorem Decodes.arm (h : Decodes H B) : RowArm H := by
  obtain ⟨R,S,a,b,h⟩ := h
  let U := liftPerm (Equiv.refl F) (fun _ => aff 1 1 (by decide))
  have hu (i j : Axis) : A B (U i) j = A B i j + j.1 := by
    change A B (i.1,1*i.2+1) j = _
    simp only [A]
    ring
  let T := (R.symm.trans U).trans R
  let α := fun r => tone (a (U (R.symm r)) - a (R.symm r))
  let v := fun t => tone (S.symm t).1
  refine ⟨T,α,v, (fun _ => tone_unit _),(fun _ => tone_unit _),
    ⟨S (1,0),S (0,0),?_⟩,?_⟩
  · intro hv
    have h₁ : (1 : F) = 0 := by
      simpa only [v,Equiv.symm_apply_apply] using tone_inj hv
    exact (by decide : (1 : F) ≠ 0) h₁
  · intro r t
    obtain ⟨i,rfl⟩ := R.surjective r
    obtain ⟨j,rfl⟩ := S.surjective t
    simp only [T,α,v,Equiv.trans_apply,Equiv.symm_apply_apply,h]
    rw [← tone_add,← tone_add,hu]
    exact congrArg tone (by ring)

theorem Decodes.physical (h : Decodes H B) :
    Butson H ∧ Gram (fun j i => H i j) ∧ RowArm H := by
  have arm := h.arm
  obtain ⟨R,S,a,b,h⟩ := h
  refine ⟨⟨?_,read_gram (chart_rows B) h⟩,?_,arm⟩
  · intro r t
    obtain ⟨i,rfl⟩ := R.surjective r
    obtain ⟨j,rfl⟩ := S.surjective t
    rw [h i j,tone_fifth]
  · refine read_gram (R := S) (S := R) (a := b) (b := a) (chart_cols B) ?_
    intro j i
    rw [h i j]
    exact congrArg tone (by ring)

theorem chart_decodes (B : Chart) : Decodes (table (A B)) B := by
  refine ⟨Equiv.refl _,Equiv.refl _,(fun _ => 0),(fun _ => 0),?_⟩
  intro i j
  simp [table]

/-- Full physical row-arm recognition, including the fifth alphabet. -/
theorem row_arm_iff (H : Square) :
    Butson H ∧ RowArm H ↔ ∃ B : Chart, Decodes H B := by
  constructor
  · exact fun h => extract h.1 h.2
  · rintro ⟨B,h⟩
    exact ⟨h.physical.1,h.physical.2.2⟩

end LegendrePairs.Order25.Lines
