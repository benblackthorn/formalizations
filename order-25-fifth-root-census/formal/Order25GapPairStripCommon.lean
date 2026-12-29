module

public import Order25GapPairStripKill
import Order25GapPairTriangles
import Order25GapPairRational

public section

/- Equality of the actual rational velocity sets, not just a count.
   Keep the original marks; compare the same inspected Fourier variable. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.Strips

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open LegendrePairs.Order25.Lines (tone)

theorem irrelevant (d : Sheet) (w : F) (hw : w ≠ 0) {x : Modes}
    (hx : mixedRead x = 0) : Visible d w x ↔ Edges true w x := by
  have equal (a c : Axis) :
      tone (-(w*cross d a c)) * x c (inFreq w a c) =
        tone (-(w*tilt true*cost a c)) * x c (inFreq w a c) := by
    rcases a with ⟨s,k⟩
    rcases c with ⟨t,l⟩
    by_cases es : t=s
    · subst t
      simp [cross,cost]
    by_cases ek : l=k
    · subst l
      simp [cross,cost]
    have dead : x (t,l) (inFreq w (s,k) (t,l)) = 0 := by
      exact congrFun (congrFun (congrFun (congrFun hx t) l)
        (hop w hw ek)) (hop w hw (port_ne l es))
    rw [dead,mul_zero,mul_zero]
  unfold Visible Edges
  simp only [equal]

theorem same_common {z : Params} (hz : z ≠ (0,0,0)) (x : Modes) :
    Common (small z) x ↔ x ∈ allClocks true := by
  constructor
  · intro h
    apply (every_edges true _).mpr
    exact fun w hw => (irrelevant _ w hw (mixed_vanish hz h)).mp (h w hw)
  · intro h w hw
    exact (irrelevant _ w hw (mixed_zero h)).mpr ((every_edges true x).mp h w hw)

theorem witness_marks (c : Axis) (X : Motion ℚ) :
    X ∈ velocities ℚ phase witness c ↔
      inspect X ∈ allClocks true ∧ (∀ j, X c j = 0) ∧ ∀ i, X i c = 0 := by
  rw [← witness_slots,literal_space]
  change (Matrix.of X ∈ eqs (Rat.castHom ℂ) (board true 1) ∧
    (∀ i, X i c=0) ∧ ∀ j, X c j=0) ↔ _
  rw [rational_modes,every_iff]
  exact ⟨fun e => ⟨e.1,e.2.2,e.2.1⟩,fun e => ⟨e.1,e.2.2,e.2.1⟩⟩

theorem same_rational {z : Params} (hz : z ≠ (0,0,0)) (c : Axis) :
    velocities ℚ phase (shifted z) c = velocities ℚ phase witness c := by
  apply Set.ext
  intro X
  rw [(at_marks z c 0 X).2,witness_marks,same_common hz]

theorem zero_slot : shifted (0,0,0) = mate := by
  funext i l
  simp [shifted,mate,chart]

theorem rational_values (z : Params) :
    defect ℚ phase (shifted z) = if z=(0,0,0) then 40 else 16 := by
  by_cases h : z=(0,0,0)
  · rw [ite_eq_left h,h,zero_slot]
    exact named_values.2.2.2.2.1
  · rw [ite_eq_right h,defect,same_rational h]
    exact named_values.2.2.2.1

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.Strips
end
