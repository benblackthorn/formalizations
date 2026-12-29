module

public import Cyc22EraseDerivLight

public section

/- The raw evaluation kills all 68 displayed equations. In the
   square replacement the last independent row is the cleared row. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Transfer
open scoped BigOperators Classical

variable {q : ℂ} {k : ↥(roster q)} {h w a : G → ℂ}

theorem dual_at (hq : IsPrimitiveRoot q 22) (h : G → ℂ) (i : G) :
    h i + dual q (u0 q h) i = 0 := by
  have u (j : G) : u0 q h j = -reflected q h j := by
    rw [u0,reflected,wave_read,neg_div]
  have e : dual q (u0 q h) i = -fwd q (reflected q h) i := by
    rw [dual,fwd,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [u,mul_neg,phase_swap q j i]
  rw [e,wave_inverse hq,add_neg_cancel]

variable (c : Choice q k h w)

theorem pt_annihilate (hq : IsPrimitiveRoot q 22) (i : G) :
    pt q h w (equation c (.annihilate i)) = 0 := by
  change pt q h w (Dv i + dual q Uv i) = 0
  rw [map_add,pt_d q h w]
  have e : pt q h w (dual q Uv i) = dual q (u0 q h) i := by
    rw [dual,dual,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    change pt q h w (scalar (phase q j i)*Uv j) = phase q j i*u0 q h j
    rw [map_mul,pt_c q h w,pt_u q h w]
  rw [e,dual_at hq]

theorem pt_equation (m : Marks q k h w) (hq : IsPrimitiveRoot q 22) (i : Row) :
    pt q h w (equation c i) = 0 := by
  cases i with
  | normalize =>
    change pt q h w (Xv c.L - scalar (wave q w c.L)) = 0
    rw [map_sub,pt_x q h w,pt_c q h w,sub_self]
  | conormal =>
    change pt q h w (Dv c.I - scalar (h c.I)) = 0
    rw [map_sub,pt_d q h w,pt_c q h w,sub_self]
  | time i =>
    change pt q h w (Xv i*Dv i-vr*α c i) = 0
    rw [map_sub,map_mul,map_mul,pt_x q h w,pt_d q h w,pt_r q h w,zero_mul,sub_zero]
    by_cases hi : i ∈ A q k
    · rw [(m.time i).mpr hi,zero_mul]
    · rw [m.offD i (Finset.mem_compl.mpr hi),mul_zero]
  | freq j =>
    change pt q h w (Yv q j*Uv j-vr*β c j) = 0
    rw [map_sub,map_mul,map_mul,pt_y q h w,pt_u q h w,pt_r q h w,zero_mul,sub_zero]
    by_cases hj : j ∈ B q k
    · rw [(m.freq j).mpr hj,zero_mul]
    · rw [m.offU j (Finset.mem_compl.mpr hj),mul_zero]
  | annihilate i => exact pt_annihilate c hq i

theorem pt_trimmed (m : Marks q k h w) (hq : IsPrimitiveRoot q 22) (i : Tag) :
    pt q h w (trimmed c i) = 0 := by
  rcases i with _ | (i | (j | i))
  · exact pt_clear c m
  · by_cases li : i = c.L
    · rw [trimmed,ite_eq_left li,pt_equation c m hq]
    · by_cases ii : i = c.I
      · rw [trimmed,ite_eq_right li,ite_eq_left ii,pt_equation c m hq]
      · rw [trimmed,ite_eq_right li,ite_eq_right ii,pt_equation c m hq]
  · exact pt_equation c m hq (.freq j)
  · exact pt_equation c m hq (.annihilate i)

theorem pt_cut (m : Marks q k h w) (hq : IsPrimitiveRoot q 22) :
    cut c ≤ RingHom.ker (pt q h w).toRingHom := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact pt_trimmed c m hq i

end Cyc22.LengthInterface.Erasure.Moving.Patch.Transfer
end
