module

public import Order25PrintedWeightedPassageSolution
import Order25PrimaryCycleControl
import Order25LinesTone

/-! Test strict loss of real defect and show that the row and column equations can differ
without unitarity. -/

public section
noncomputable section

namespace LegendrePairs.Order25.FifthCensus.GapData

open scoped Classical ComplexConjugate Matrix
open _root_.Order25.ScalarCycleSums (Cycle)
open GapPair.Projected.General (letter)
open GapPair.Projected.FourierRigidity (printedProfile)
open ProfileData (Directions sameProfile plain)
open GapPair.Projected (compare_self)

/-- At key 0 the direction is the identity; at 4 it fixes 0 and 1
but sends 3 to 4. The same common input permutation cannot realize
these as two affine images of a constant direction. -/
private theorem probe_nonconstant : ¬ sameProfile plain (printedProfile 1) := by
  rintro ⟨g,u,v,hu,hv⟩
  have h (k s : F) : printedProfile 1 k s = u k * g.1 s + v k := hv k s
  have e (s : F) : u 0 * (printedProfile 1 4 s - printedProfile 1 4 0) =
      u 4 * (printedProfile 1 0 s - printedProfile 1 0 0) := by
    rw [h,h,h,h]
    ring
  have facts : printedProfile 1 4 0 = 0 ∧ printedProfile 1 0 0 = 0 ∧
      printedProfile 1 4 1 = 1 ∧ printedProfile 1 0 1 = 1 ∧
      printedProfile 1 4 3 = 4 ∧ printedProfile 1 0 3 = 3 := by decide
  obtain ⟨z4,z0,o4,o0,t4,t0⟩ := facts
  have same : u 0 = u 4 := by
    simpa only [o4,o0,z4,z0,sub_zero,mul_one] using e 1
  have diff : u 4 * 4 = u 4 * 3 := by
    simpa only [same,t4,t0,z4,z0,sub_zero] using e 3
  exact hu 4 ((show u 4 = u 4 * 4 - u 4 * 3 by ring).trans (sub_eq_zero.mpr diff))

/-- The global count on a charged physical five-cycle and a separate
nonconstant row on which 113 full directions become 64 after marking.
The unitary clause is also applied at the two-dimensional identity. -/
theorem printedWeightedPassage_literals :
    (∃ π : Directions, ∃ p : Equiv.Perm Grid, ∃ D z,
      (∀ i, p i = primaryFrequencyStep π i) ∧
      Nat.card (PrimaryCycleSites p z) = 5 ∧ primaryCycleCharge p π D z = 1 ∧
      primaryFrequencyGain π D (p.symm z) = 1 ∧
      defect ℝ (letter π D) < defect ℝ (letter π 0) ∧
      defect ℝ (letter π D) + 49 =
        (Finset.univ.filter fun c : Cycle p => primaryCycleCharge p π D c.out = 0).card) ∧
    (∃ q : Equiv.Perm Grid,
      (∀ z, q z = primaryFrequencyStep (printedProfile 1) z) ∧
      Fintype.card (Cycle q) = 113 ∧ ¬ sameProfile plain (printedProfile 1) ∧
      let B := letter (printedProfile 1) 0
      isButson B ∧ defect ℝ B = 64 ∧ signed B < 80 ∧ defect ℝ (transposed B) = 64) ∧
    (∃ U : Matrix (Fin 2) (Fin 2) ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      ∀ V : Fin 2 → Fin 2 → ℂ,
        (∀ i r, (∑ j, U i j * conj (U r j) * (V i j - V r j)) = 0) ↔
          (∀ i r, (∑ j, U j i * conj (U j r) * (V j i - V j r)) = 0)) := by
  refine ⟨?_,?_,?_⟩
  · obtain ⟨π,p,D,z,hp,hn,hc,hg,hd⟩ := PrimaryProduct.strict_drop_literal
    obtain ⟨q,hq,_,counts⟩ := printedWeightedPassage.2.2.2.1 π
    have e : q = p := Equiv.ext fun i => (hq i).trans (hp i).symm
    subst q
    exact ⟨π,p,D,z,hp,hn,hc,hg,hd,(counts D).2⟩
  · obtain ⟨q,hq,size⟩ := printed_weighted_passage_native.2.2.2.2.1 (1 : Fin 10)
    let B := letter (printedProfile 1) 0
    have hb : isButson B :=
      ⟨fun i j => Lines.tone_fifth (B i j),
        (GapPair.Projected.General.sound (printedProfile 1) 0).1⟩
    have hr : defect ℝ B = 64 := (printedWeightedPassage.2.2.1 (1 : Fin 10)).2.1
    have gap := (printedWeightedPassage.2.2.2.2.2.1 (printedProfile 1)
      probe_nonconstant 0 B (Or.inl (compare_self B))).2
    have flip := (printedWeightedPassage.2.2.2.2.2.2.1 B hb).2.1
    exact ⟨q,hq,size,probe_nonconstant,hb,hr,gap,flip.symm.trans hr⟩
  · let U : Matrix (Fin 2) (Fin 2) ℂ := 1
    have hl : Uᴴ * U = 1 := by rw [show U = 1 from rfl,Matrix.conjTranspose_one,one_mul]
    have hr : U * Uᴴ = 1 := by rw [show U = 1 from rfl,Matrix.conjTranspose_one,one_mul]
    exact ⟨U,hl,hr,printedWeightedPassage.2.2.2.2.2.2.2 (Fin 2) U hl hr⟩

/-- The proposed equality entails this false subclaim even retaining
the original permutation and its entire filtered count. -/
theorem weighted_passage_equality_refuted :
    ¬ (∀ π : Directions, ∃ p : Equiv.Perm Grid,
      (∀ i, p i = primaryFrequencyStep π i) ∧ ∀ D : PhaseTable,
        defect ℝ (letter π D) = defect ℝ (letter π 0) ∧
        defect ℝ (letter π D) + 49 =
          (Finset.univ.filter fun c : Cycle p => primaryCycleCharge p π D c.out = 0).card) := by
  intro h
  apply PrimaryProduct.constant_profile_dimension_refuted
  intro π D
  obtain ⟨_,_,bad⟩ := h π
  exact (bad D).1

/-- Removing unitarity fails on a board with first row (1,1) and second row zero.
Velocities constant down the columns kill the row equations but not the column ones. -/
theorem nonunitary_counterexample :
    ∃ (U : Matrix (Fin 2) (Fin 2) ℂ) (V : Fin 2 → Fin 2 → ℂ),
      (∀ i r, (∑ j, U i j * conj (U r j) * (V i j - V r j)) = 0) ∧
        (∑ j, U j 0 * conj (U j 1) * (V j 0 - V j 1)) ≠ 0 := by
  let U : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i _ => if i = 0 then 1 else 0
  let V : Fin 2 → Fin 2 → ℂ := fun _ j => if j = 0 then 1 else 0
  refine ⟨U,V,?_,?_⟩
  · intro i r
    simp [V]
  · simp [U,V]

end LegendrePairs.Order25.FifthCensus.GapData
end
