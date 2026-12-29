module

public import Cyc22LiveTurn

public section

open scoped BigOperators

/- Actual signed radial functional. A and B are the incident zero
   sets, with V the original right mask and B = −Vᶜ. No determinants. -/
noncomputable section
namespace Cyc22.LengthInterface.Boundary.Flux

export RF.CyclicRootRoles.At22 (Vec)
/-- Reciprocal constraints in position and frequency for a proposed direction. -/
@[expose] def Direction (q : ℂ) (A V : Finset G) (h a : Vec) : Prop :=
  (∀ i ∈ A, h i * a i = 1) ∧
  (∀ j ∈ freqZeros V, weightLine q h j * wave q a j = -1)

/-- Difference of frequency and position sums of the radial ratios. -/
@[expose] def value (q : ℂ) (A V : Finset G) (w a : Vec) : ℂ :=
  -(∑ i ∈ Aᶜ, a i / wave q w i) +
    ∑ j ∈ (freqZeros V)ᶜ, wave q a j / wave q (wave q w) j

theorem read (q : ℂ) (A V : Finset G) :
    Radial q A V ↔ ∃ h w a : Vec, Lines q A V h w ∧
      Direction q A V h a ∧ value q A V w a ≠ 0 := by
  constructor
  · rintro ⟨h,w,a,l,ea,eb,v⟩
    exact ⟨h,w,a,l,⟨ea,eb⟩,v⟩
  rintro ⟨h,w,a,l,⟨ea,eb⟩,v⟩
  exact ⟨h,w,a,l,ea,eb,v⟩

variable {q : ℂ} {A V : Finset G} {h w : Vec}

theorem units (hq : IsPrimitiveRoot q 22) (s : Lines q A V h w) :
    (∀ i ∈ A, h i ≠ 0) ∧
    (∀ j ∈ freqZeros V, weightLine q h j ≠ 0) ∧
    (∀ i ∈ Aᶜ, wave q w i ≠ 0) ∧
    (∀ j ∈ (freqZeros V)ᶜ, wave q (wave q w) j ≠ 0) := by
  have t := moving_lines hq s
  exact ⟨fun i hi => (s.1 i).mpr hi,fun j hj => (t.1 j).mpr hj,
    fun i hi => (t.2.1 i).mpr hi,fun j hj => (t.2.2.2 j).mpr hj⟩

theorem wave_scale {a b : Vec} (q : ℂ) (c : ℂ) (e : ∀ i, c * a i = b i) (j : G) :
    c * wave q a j = wave q b j := by
  unfold wave
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [← e i]
  ring

theorem wave_diff (q : ℂ) (a b : Vec) (j : G) :
    wave q (fun i => b i - a i) j = wave q b j - wave q a j := by
  unfold wave
  simp only [mul_sub,Finset.sum_sub_distrib]

theorem wave_shift {a b x : Vec} (q c : ℂ) (e : ∀ i, b i = a i + c * x i) (j : G) :
    wave q b j = wave q a j + c * wave q x j := by
  unfold wave
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [e i]
  ring

end Cyc22.LengthInterface.Boundary.Flux
end
