module

public import RFT41OrdinaryOpenQuad
public import RFT41OrdinarySection
import Mathlib.Topology.Algebra.Module.FiniteDimension

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary

open Module
open scoped Classical

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] (L : I → Dual ℂ E) (j : I)

/-- Points of the set avoiding the indicated hyperplanes. -/
abbrev away (J : Finset I) (s : Set E) : Set E := {x | x ∈ s ∧ ∀ i ∈ J, L i x ≠ 0}

theorem real_cont (l : Dual ℂ E) : Continuous (realCut l) :=
  Complex.continuous_re.comp l.continuous_of_finiteDimensional

theorem imag_cont (l : Dual ℂ E) : Continuous (imagCut l) :=
  Complex.continuous_im.comp l.continuous_of_finiteDimensional

omit [FiniteDimensional ℂ E] in
theorem mem_axial {f : E →ₗ[ℝ] ℝ} {x : E} : x ∈ axial f ↔ f x ≠ 0 := by
  change f x < 0 ∨ 0 < f x ↔ f x ≠ 0
  exact ne_iff_lt_or_gt.symm

omit [FiniteDimensional ℂ E] in
theorem two_axes (l : Dual ℂ E) (x : E) :
    x ∈ axial (realCut l) ∪ axial (imagCut l) ↔ l x ≠ 0 := by
  rw [Set.mem_union, mem_axial, mem_axial]
  change (l x).re ≠ 0 ∨ (l x).im ≠ 0 ↔ l x ≠ 0
  constructor
  · intro h he
    rw [he, Complex.zero_re, Complex.zero_im] at h
    exact h.elim (fun e => e rfl) (fun e => e rfl)
  · intro h
    by_cases hr : (l x).re = 0
    · exact Or.inr (fun hi => h (Complex.ext hr hi))
    · exact Or.inl hr

omit [Fintype I] [FiniteDimensional ℂ E] in
theorem away_insert (K : Finset I) (i : I) (s : Set E) :
    away L (insert i K) s =
      away L K s ∩ (axial (realCut (L i)) ∪ axial (imagCut (L i))) := by
  ext x
  rw [Set.mem_inter_iff, two_axes]
  constructor
  · rintro ⟨hs, h⟩
    exact ⟨⟨hs, fun k hk => h k (Finset.mem_insert_of_mem hk)⟩, h i (Finset.mem_insert_self i K)⟩
  · rintro ⟨⟨hs, h⟩, hi⟩
    refine ⟨hs, fun k hk => ?_⟩
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact hi
    · exact h k hk

omit [Fintype I] [DecidableEq I] [FiniteDimensional ℂ E] in
theorem away_mix (K : Finset I) (s t : Set E) :
    away L K s ∩ t = away L K (s ∩ t) := by
  ext x
  exact ⟨fun ⟨⟨hs, h⟩, ht⟩ => ⟨⟨hs, ht⟩, h⟩, fun ⟨⟨hs, ht⟩, h⟩ => ⟨⟨hs, h⟩, ht⟩⟩

omit [Fintype I] [DecidableEq I] [FiniteDimensional ℂ E] in
theorem away_empty (s : Set E) : away L ∅ s = s := by ext; simp [away]

omit [Fintype I] in
theorem away_piece (K : Finset I) {s : Set E} (hs : Piece s) : Piece (away L K s) := by
  induction K using Finset.induction_on with
  | empty => rw [away_empty]; exact hs
  | @insert i K _ ih =>
    rw [away_insert]
    exact .meet ih (.join (axial_piece (real_cont (L i))) (axial_piece (imag_cont (L i))))

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary
