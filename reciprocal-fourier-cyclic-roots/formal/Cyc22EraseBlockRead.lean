module

public import Cyc22EraseBlockFlip

public section

/- Only the labels in the original surviving V are free.
   The values on Vᶜ are forced by the reflected heavy rows. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.RadialBlock
open scoped BigOperators Classical

variable {q : ℂ} {V : Finset G} {h w a : G → ℂ}

/-- Column values completed outside the set by reciprocal Fourier values. -/
@[expose] def fill (q : ℂ) (V : Finset G) (h : G → ℂ) (p : ↥V → ℂ) (i : G) :=
  if hi : i ∈ V then p ⟨i,hi⟩ else (wave q h i)⁻¹

theorem forced (nh : ExactSupport (wave q h) Vᶜ) (p : ↥V → ℂ)
    (i : G) (hi : i ∈ Vᶜ) :
    wave q h i * fill q V h p i = 1 := by
  rw [fill,dite_eq_right (Finset.mem_compl.mp hi)]
  exact mul_inv_cancel₀ ((nh i).mpr hi)

theorem extract (nh : ExactSupport (wave q h) Vᶜ) (z : G → ℂ)
    (eqn : ∀ i ∈ Vᶜ, wave q h i * z i = 1) :
    fill q V h (fun j => z j.val) = z := by
  funext i
  by_cases hi : i ∈ V
  · rw [fill,dite_eq_left hi]
  · have out : i ∈ Vᶜ := Finset.mem_compl.mpr hi
    apply mul_left_cancel₀ ((nh i).mpr out)
    exact (forced nh _ i out).trans (eqn i out).symm

/-- Support lines and reciprocal equations with nonzero radial value for the filled vector. -/
@[expose] def Test (q : ℂ) (A V : Finset G) (h w : G → ℂ) (p : ↥V → ℂ) : Prop :=
  let z := fill q V h p
  Lines q A V h w ∧
  (∀ i ∈ A, h i * wave q z i = 1) ∧
  (-(∑ i ∈ Aᶜ, wave q z i / wave q w i) + ∑ i ∈ V, z i / w i) ≠ 0

variable {k : ↥(roster q)}

theorem fixed (hq : IsPrimitiveRoot q 22) :
    radialData q k h w a ↔
    ∃ p : ↥(k.val.2) → ℂ, a = wave q (fill q k.val.2 h p) ∧
      Test q k.val.1 k.val.2 h w p := by
  constructor
  · rintro ⟨line,heavy,freq,live⟩
    have nh : ExactSupport (wave q h) (k.val.2)ᶜ := line.2.2.1
    have nw : ExactSupport w k.val.2 := line.2.1
    let z := reflected q a
    have read : wave q z = a := by rw [← wave_read]; exact wave_inverse hq a
    have hforced : ∀ i ∈ (k.val.2)ᶜ, wave q h i * z i = 1 := by
      apply (heavy_iff hq k.val.2 h z).mp
      rw [read]
      exact freq
    have full := extract nh z hforced
    refine ⟨fun j => z j.val,?_,?_⟩
    · rw [full,read]
    · unfold Test
      rw [full]
      refine ⟨line,?_,?_⟩
      · rw [read]; exact heavy
      · rw [← light_sum hq nw z,read]
        exact live
  · rintro ⟨p,rfl,hp⟩
    obtain ⟨line,heavy,live⟩ := hp
    have nh : ExactSupport (wave q h) (k.val.2)ᶜ := line.2.2.1
    have nw : ExactSupport w k.val.2 := line.2.1
    let z := fill q k.val.2 h p
    refine ⟨line,heavy,(heavy_iff hq k.val.2 h z).mpr (forced nh p),?_⟩
    change (-(∑ i ∈ (k.val.1)ᶜ, wave q z i / wave q w i) +
      ∑ j ∈ (freqZeros k.val.2)ᶜ, wave q (wave q z) j / wave q (wave q w) j) ≠ 0
    rw [light_sum hq nw z]
    exact live

theorem reduce_radial (hq : IsPrimitiveRoot q 22) (k : ↥(roster q)) :
    Radial q k.val.1 k.val.2 ↔
      ∃ h w : G → ℂ, ∃ p : ↥(k.val.2) → ℂ, Test q k.val.1 k.val.2 h w p := by
  rw [radial_iff]
  constructor
  · rintro ⟨h,w,a,data⟩
    obtain ⟨p,_,test⟩ := (fixed hq).mp data
    exact ⟨h,w,p,test⟩
  · rintro ⟨h,w,p,test⟩
    exact ⟨h,w,wave q (fill q k.val.2 h p),(fixed hq).mpr ⟨p,rfl,test⟩⟩

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.RadialBlock
end
