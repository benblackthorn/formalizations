module

public import Order25PrintedPlainOffFourierBoundStatement
import Order25GapPairBasicProduct
import Order25SpectrumBills
import Order25SpectrumLocalRanks
import Order25LinesMoments
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Establish the bound for constant profiles outside the Fourier case and test its hypothesis
at zero offset. -/

public section
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapData

open GapPair (NZ nz_size pure_size)
open GapPair.Projected.General (basic digit_at letter rational_floor real_size toll)
open GapPair.Projected.General.UniformCase
  (bill leg pt invariant moment moments poly exact_bill Covers Tag Double Narrow
    total_cover linear_cover const_cover sample complete diagonalized spectrum)
open LegendrePairs.Order25.Lines (five_sum)

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

private theorem printed_bound_letter (D : PhaseTable) :
    letter basic D = printedPlainBoundBoard D := by
  funext i j
  rw [digit_at]
  change i.2*j.1+D (i.1,j.1)+j.2*i.1 = i.2*j.1+i.1*j.2+D (i.1,j.1)
  rw [add_right_comm (i.2*j.1) (D (i.1,j.1)) (j.2*i.1),mul_comm j.2 i.1]

private theorem printed_cover_bound {D : PhaseTable} {I : Type} [Fintype I]
    (f : I → Tag) (cov : Covers (moments D) f) (few : Fintype.card I≤40) :
    GapPair.Projected.defect ℝ phase (letter basic D)≤56 := by
  have up := GapPair.Projected.Strips.linear_bound (sample D f) (complete f cov)
  rw [Module.finrank_prod,Module.finrank_pi,Module.finrank_pi,pure_size,← real_size basic D] at up
  have e : GapPair.Projected.defect ℝ phase (letter basic D)+49≤105 :=
    up.trans (Nat.add_le_add_left few 65)
  omega

private theorem zero_moments_fourier (D : PhaseTable)
    (h₁ : (moments D).total=0) (h₂ : (moments D).horiz=0)
    (h₃ : (moments D).skew=0) (h₄ : (moments D).axis=0)
    (h₅ : (moments D).vert=0) (h₆ : (moments D).bias=0) :
    (GapPair.Projected.angular phase (letter basic D) 1).charpoly = fourier := by
  have pay (a c h : F) : poly (moments D) a c h=0 := by
    simp only [poly,h₁,h₂,h₃,h₄,h₅,h₆,zero_mul,zero_add]
  refine (diagonalized ?_).trans spectrum
  rintro ⟨s,k⟩ ⟨x,r⟩
  by_cases hx : x=0
  · subst x
    simp [bill,leg,toll,pt]
  · let h : NZ := ⟨x,hx⟩
    let c := r/x
    let i := k/x
    let b := s-i*r
    have pos : pt (b,0) (x,r) i = (s,k) := by
      change (s-i*r+i*r,0+k/x*x)=(s,k)
      rw [sub_add_cancel,zero_add,div_mul_cancel₀ _ hx]
    rw [← pos,invariant]
    have e := exact_bill D b c h
    rw [pay,mul_zero] at e
    rw [show (x,r)=(h.val,c*h.val) from Prod.ext rfl (div_mul_cancel₀ r hx).symm]
    exact e

private theorem plain_off_fourier_real (D : PhaseTable)
    (off : (GapPair.Projected.angular phase (letter basic D) 1).charpoly ≠ fourier) :
    GapPair.Projected.defect ℝ phase (letter basic D)≤56 := by
  let m := moments D
  have double : Fintype.card Double≤40 := by decide
  have narrow : Fintype.card Narrow≤40 := by
    simp only [Narrow,Fintype.card_prod,Fintype.card_sum,nz_size,F,ZMod.card]; decide
  by_cases ht : m.total=0
  · by_cases hlin : m.horiz≠0 ∨ m.skew≠0
    · obtain ⟨f,cov⟩ := linear_cover m ht hlin
      exact printed_cover_bound f cov narrow
    · have hh : m.horiz=0 := by by_contra e; exact hlin (Or.inl e)
      have hs : m.skew=0 := by by_contra e; exact hlin (Or.inr e)
      by_cases htail : m.axis≠0 ∨ m.vert≠0 ∨ m.bias≠0
      · obtain ⟨f,cov⟩ := const_cover m ht hh hs htail
        exact printed_cover_bound f cov double
      · have ha : m.axis=0 := by by_contra e; exact htail (Or.inl e)
        have hv : m.vert=0 := by by_contra e; exact htail (Or.inr (Or.inl e))
        have hb : m.bias=0 := by by_contra e; exact htail (Or.inr (Or.inr e))
        exact (off (zero_moments_fourier D ht hh hs ha hv hb)).elim
  · obtain ⟨f,cov⟩ := total_cover m ht
    exact printed_cover_bound f cov double

theorem printed_plain_off_fourier_bound_native (D : PhaseTable)
    (off : (angular (printedPlainBoundBoard D) 1).charpoly ≠ fourier) :
    defect ℝ (printedPlainBoundBoard D) ≤ 56 ∧ signed (printedPlainBoundBoard D) ≤ 40 := by
  have off' : (GapPair.Projected.angular phase (letter basic D) 1).charpoly ≠ fourier := by
    rw [GapPair.Projected.positive_angle,printed_bound_letter]
    exact off
  have r : defect ℝ (printedPlainBoundBoard D) ≤ 56 := by
    simpa only [printed_bound_letter] using! plain_off_fourier_real D off'
  have q : 16 ≤ defect ℚ (printedPlainBoundBoard D) := by
    simpa only [printed_bound_letter] using! rational_floor basic D
  refine ⟨r,?_⟩
  unfold signed
  omega

theorem printedPlainOffFourierBound : printedPlainOffFourierBoundClaim :=
  printed_plain_off_fourier_bound_native

private def quarticOffset : PhaseTable := fun sk => sk.1^4*sk.2^4

private theorem quartic_bill : bill quarticOffset (0,0) (1,1)=2 := by
  rw [bill,five_sum]
  simp only [leg,toll,pt,quarticOffset]; decide

private theorem quartic_off :
    (angular (printedPlainBoundBoard quarticOffset) 1).charpoly ≠ fourier := by
  intro h
  have e : (GapPair.Projected.angular phase (letter basic quarticOffset) 1).charpoly=fourier := by
    rw [GapPair.Projected.positive_angle,printed_bound_letter]
    exact h
  have z := GapPair.Projected.FourierRigidity.no_charge e (0,0) (1,1)
  rw [quartic_bill] at z
  exact (show (2:F) ≠ 0 by decide) z

/-- Actual gauge-reduced D(s,k)=s⁴k⁴ is off-Fourier and instantiates both bounds. -/
theorem printedPlainOffFourierBoundLiteral :
    (angular (printedPlainBoundBoard (fun sk => sk.1^4*sk.2^4)) 1).charpoly ≠ fourier ∧
    defect ℝ (printedPlainBoundBoard (fun sk => sk.1^4*sk.2^4)) ≤ 56 ∧
      signed (printedPlainBoundBoard (fun sk => sk.1^4*sk.2^4)) ≤ 40 :=
  ⟨quartic_off,(printedPlainOffFourierBound quarticOffset quartic_off).1,
    (printed_plain_off_fourier_bound_native quarticOffset quartic_off).2⟩

private theorem zero_plain_board : printedPlainBoundBoard (fun _ => 0) = SixTables.member 0 := by
  funext i j
  simp [printedPlainBoundBoard,ProfileData.entry,ProfileData.plain,SixTables.member,SixTables.code]

/-- Omitting the premise would misclassify the zero-offset Fourier board.
Its actual dephased real dimension is 96, not at most 56. -/
theorem unconditional_plain_56_refuted :
    ¬ (∀ D : PhaseTable,
      defect ℝ (printedPlainBoundBoard D) ≤ 56 ∧ signed (printedPlainBoundBoard D) ≤ 40) := by
  intro proposed
  have bad := (proposed (fun _ => 0)).1
  rw [zero_plain_board] at bad
  have full : defect ℝ (SixTables.member 0)+49=145 :=
    GapPair.Projected.FourierRigidity.LocalPacket.real_count 0
  have exactReal : defect ℝ (SixTables.member 0)=96 :=
    Nat.add_right_cancel (show defect ℝ (SixTables.member 0)+49=96+49 from full)
  rw [exactReal] at bad
  exact (show ¬((96:ℕ) ≤ 56) by decide) bad

end LegendrePairs.Order25.FifthCensus.GapData
end
