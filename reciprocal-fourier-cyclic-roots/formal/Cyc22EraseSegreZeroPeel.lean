module

public import Cyc22EraseSegreZeroTop

public section

/- Weighted pencil: no normalization by the section until its unit is proved. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior.Spread
open scoped BigOperators Classical

variable {R : Type} [CommRing R] [Algebra ℂ R]
variable {s z x : R} {K : Finset R}

theorem reduce_pure {P : Param}
    (one : ∃ B, SpanP s K B ∧ ev s P * z = s*B)
    (big : ∃ B, SpanP s (insert z K) B ∧ x = s*B) :
    ∃ y, SpanP s K y ∧ ev s P*x = s*y := by
  obtain ⟨B,hb,ez⟩ := one
  obtain ⟨A,ha,ex⟩ := big
  obtain ⟨Q,C,hc,ea⟩ := split_out ha
  refine ⟨ev s P*C + s*(ev s Q*B),.add (.scale P hc) (.free (.scale Q hb)),?_⟩
  calc
    _ = s*(ev s P*C + ev s Q*(ev s P*z)) := by rw [ex,ea]; ring
    _ = _ := by rw [ez]; ring

theorem peel_pure (K : Finset R)
    (step : ∀ x, SpanP s K x → ∃ B, SpanP s K B ∧ x = s*B) :
    ∃ P : Param, ev (0:ℂ) P = 1 ∧ ∀ x, SpanP s K x → ev s P*x = 0 := by
  induction K using Finset.induction_on with
  | empty =>
    refine ⟨1,map_one _,?_⟩
    intro x hx
    rw [empty_span hx,mul_zero]
  | @insert z K _ ih =>
    obtain ⟨A,ha,ez⟩ := step z (.basic (Finset.mem_insert_self _ _))
    obtain ⟨P,B,hb,ea⟩ := split_out ha
    have one : ∃ C, SpanP s K C ∧ ev s (factor P)*z = s*C := by
      refine ⟨B,hb,?_⟩
      rw [ea] at ez
      calc
        _ = z-s*(ev s P*z) := by rw [factor_eval]; ring
        _ = s*(B+ev s P*z)-s*(ev s P*z) := congrArg (fun y => y-s*(ev s P*z)) ez
        _ = _ := by ring
    have rest (x : R) (hx : SpanP s K x) : ∃ C, SpanP s K C ∧ x = s*C := by
      obtain ⟨C,hc,e⟩ := reduce_pure one (step x (enlarge z hx))
      refine ⟨C+ev s P*x,.add hc (.scale P hx),?_⟩
      calc
        _ = ev s (factor P)*x + s*(ev s P*x) := by rw [factor_eval]; ring
        _ = _ := by rw [e,mul_add]
    obtain ⟨Q,hQ,kill⟩ := ih rest
    refine ⟨Q*factor P,by rw [map_mul,hQ,factor_zero,one_mul],?_⟩
    intro x hx
    obtain ⟨C,hc,e⟩ := reduce_pure one (step x hx)
    rw [map_mul,mul_assoc,e,mul_left_comm,kill C hc,mul_zero]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior.Spread
end
