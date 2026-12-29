module

public import Order25PrintedProjectiveRowsStatement
import Order25LinesEntries

/-! Describe the action of a projective translation on the original row classes. -/

public section

namespace LegendrePairs.Order25.FifthCensus.ProjectiveRows

open GapPair.Projected.FourierRigidity.TableProjective
  (Moves ProjectiveWord Word anchor readWord wordClass constantSetoid)
open LegendrePairs.Order25.Lines
  (Bands Gram actual_entries gram_bands normal_bands row_distinct table)

private theorem class_eq_iff (w u : Word) : wordClass w = wordClass u ↔ anchor w = anchor u :=
  ⟨Quotient.exact, Quotient.sound (s := constantSetoid) (a := w) (b := u)⟩

private theorem anchor_zero_word : anchor (0 : Word) = 0 := by
  funext j
  simp [anchor]

private theorem anchor_sum (w u : Word) :
    anchor (fun j => anchor w j + anchor u j) = fun j => anchor w j + anchor u j := by
  funext j
  simp [anchor]

/-- This quotient addition is exactly the addition used in the physical kernel predicate. -/
theorem translate_original_word (w : Word) (v : ProjectiveWord) :
    translateClass (wordClass w) v = wordClass (fun j => w j + readWord v j) := by
  apply (class_eq_iff _ _).mpr
  funext j
  change anchor (fun k => anchor w k + readWord v k) j =
    anchor (fun k => w k + readWord v k) j
  simp only [anchor]
  ring

/-- No nonzero projective translation has a fixed projective word. -/
theorem translateClass_fixed_iff (q v : ProjectiveWord) :
    translateClass q v = q ↔ v = wordClass 0 := by
  refine Quotient.inductionOn q ?_
  intro w
  refine Quotient.inductionOn v ?_
  intro u
  change wordClass (fun j => anchor w j + anchor u j) = wordClass w ↔
    wordClass u = wordClass 0
  constructor
  · intro h
    have he := (class_eq_iff _ _).mp h
    rw [anchor_sum] at he
    apply (class_eq_iff _ _).mpr
    rw [anchor_zero_word]
    funext j
    have e := congrFun he j
    change anchor w j + anchor u j = anchor w j at e
    exact add_left_cancel (e.trans (add_zero (anchor w j)).symm)
  · intro h
    have he := (class_eq_iff _ _).mp h
    rw [anchor_zero_word] at he
    apply (class_eq_iff _ _).mpr
    rw [anchor_sum, he]
    funext j
    exact add_zero _

/-- Orthogonality prevents two original row slots sharing a projective class. -/
theorem originalRowClass_injective {H : Square} (hB : butson H)
    {e : Axis → Word} (he : ReadsOriginal H e) : Function.Injective (originalRowClass e) := by
  have read : H = table e := by
    funext i j
    exact he i j
  have gram : Gram (table e) := by
    rw [← read]
    exact hB.2
  have bands : Bands e := (gram_bands e).mp gram
  intro i j hj
  have hn : anchor (e i) = anchor (e j) := (class_eq_iff (e i) (e j)).mp hj
  exact row_distinct (normal_bands bands) (congrFun hn)

/-- The nonzero class induces a unique, different row slot at each original row. -/
theorem originalProjectiveMove_no_fixed_row {H : Square} (hB : butson H)
    {e : Axis → Word} (he : ReadsOriginal H e) (v : ProjectiveWord)
    (hv : Moves e v) (hnz : v ≠ wordClass 0) (i : Axis) :
    ∃! j : Axis, originalRowClass e j = translateClass (originalRowClass e i) v ∧ j ≠ i := by
  obtain ⟨j, hj⟩ := hv.1 i
  have hit : originalRowClass e j = translateClass (originalRowClass e i) v :=
    hj.trans (translate_original_word (e i) v).symm
  refine ⟨j, ⟨hit, ?_⟩, ?_⟩
  · rintro rfl
    exact hnz ((translateClass_fixed_iff _ _).mp hit.symm)
  · intro l hl
    exact originalRowClass_injective hB he (hl.1.trans hit.symm)

theorem originalProjectiveRows : originalProjectiveRowsClaim := by
  intro H hB
  have read : ∃ e : Axis → Word, ReadsOriginal H e := by
    obtain ⟨e, he, _⟩ := actual_entries (show LegendrePairs.Order25.Lines.Butson H from hB)
    refine ⟨e, fun i j => ?_⟩
    exact congrFun (congrFun he i) j
  exact ⟨read, fun e he => ⟨originalRowClass_injective hB he,
    originalProjectiveMove_no_fixed_row hB he⟩⟩

end LegendrePairs.Order25.FifthCensus.ProjectiveRows
