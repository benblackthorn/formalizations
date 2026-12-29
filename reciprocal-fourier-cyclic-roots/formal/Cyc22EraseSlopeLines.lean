module

public import Cyc22EraseBaseChange
public import Cyc22EraseDerivDescend

public section

/- The raw residue alone suffices for the linear kernel identities.
   It supplies no map from the r-saturation; no divided-balance
   or cotangent theorem on a putative saturated point is used. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Transfer
open scoped BigOperators Classical

variable {q : ℂ} {k : ↥(roster q)} {h w a : G → ℂ}

theorem pick_zero (z : ℂ) : repSpecial (0 : ℂ) (specialize (0 : ℂ) z) = z := by
  have e : specialize (0 : ℂ)
      (repSpecial (0 : ℂ) (specialize (0 : ℂ) z)-z) = 0 := by
    rw [map_sub,repSpecial_eq,sub_self]
  obtain ⟨u,hu⟩ := multiple_of_zero (0 : ℂ) _ e
  rw [zero_mul,sub_eq_zero] at hu
  exact hu

/-- Complex algebra map evaluating the special fibre of the zero scalar. -/
@[expose] def atZero : Fibre (0 : ℂ) →ₐ[ℂ] ℂ where
  toFun := repSpecial 0
  map_zero' := by rw [← map_zero (specialize (0 : ℂ)),pick_zero]
  map_one' := by rw [← map_one (specialize (0 : ℂ)),pick_zero]
  map_add' x y := by
    obtain ⟨s,hs⟩ := Ideal.Quotient.mkₐ_surjective (R₁:=ℂ) (parameterIdeal (0 : ℂ)) x
    obtain ⟨t,ht⟩ := Ideal.Quotient.mkₐ_surjective (R₁:=ℂ) (parameterIdeal (0 : ℂ)) y
    change specialize (0 : ℂ) s = x at hs
    change specialize (0 : ℂ) t = y at ht
    rw [← hs,← ht,← map_add,pick_zero,pick_zero,pick_zero]
  map_mul' x y := by
    obtain ⟨s,hs⟩ := Ideal.Quotient.mkₐ_surjective (R₁:=ℂ) (parameterIdeal (0 : ℂ)) x
    obtain ⟨t,ht⟩ := Ideal.Quotient.mkₐ_surjective (R₁:=ℂ) (parameterIdeal (0 : ℂ)) y
    change specialize (0 : ℂ) s = x at hs
    change specialize (0 : ℂ) t = y at ht
    rw [← hs,← ht,← map_mul,pick_zero,pick_zero,pick_zero]
  commutes' b := by rw [← (specialize (0 : ℂ)).commutes,pick_zero]

theorem read_zero (z : ℂ) : atZero (specialize (0 : ℂ) z) = z := pick_zero z

variable (c : Choice q k h w)

/-- Point of the moving chart with both scalar coordinates zero. -/
@[expose] def rawPoint (m : Marks q k h w) (hq : IsPrimitiveRoot q 22) : Germ ℂ q k h w where
  s := 0
  r := 0
  p := atZero
  X := wave q w
  D := h
  U := u0 q h
  μ := c.μ
  ν := c.ν
  unit z hz := by
    rw [read_zero] at hz
    exact ⟨z⁻¹,mul_inv_cancel₀ hz⟩
  markedR := read_zero 0
  markedX i := read_zero _
  markedD i := read_zero _
  markedU j := read_zero _
  reference := wave_read q (wave q w)
  timeSet := m.time
  freqSet := m.freq
  timeRow i := by
    by_cases hi : i ∈ A q k
    · rw [(m.time i).mpr hi,zero_mul,zero_mul]
    · rw [m.offD i (Finset.mem_compl.mpr hi),mul_zero,zero_mul]
  freqRow j := by
    rw [wave_read]
    by_cases hj : j ∈ B q k
    · rw [(m.freq j).mpr hj,zero_mul,zero_mul]
    · rw [m.offU j (Finset.mem_compl.mpr hj),mul_zero,zero_mul]
  annihilate := dual_at hq h

include c in
theorem raw_lines (m : Marks q k h w) (hq : IsPrimitiveRoot q 22) :
    Kernels q k h w := by
  let g := rawPoint c m hq
  obtain ⟨ca,cb,_⟩ := actual_masks q k
  have gauges : Gauges g :=
    ⟨⟨c.L,c.nzX,(specialize (0 : ℂ)).commutes (wave q w c.L)⟩,
     ⟨c.I,c.nzD,(specialize (0 : ℂ)).commutes (h c.I)⟩⟩
  exact g.kernels11 ca cb (g.primal_of_live (wave_inverse hq) c.L c.nzX) gauges

end Cyc22.LengthInterface.Erasure.Moving.Patch.Transfer
end
