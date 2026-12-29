module

public import Cyc22EraseSegreFlatRemainder

public section

/- Lift a basis of the entire special algebra. No reducedness or
   generic degree is implicit in the choice of representatives. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
namespace Plane.Interior.Spread.FibreBasis
open scoped BigOperators Classical

variable {R : Type} [CommRing R] [Algebra ℂ R]
variable {ι : Type} [Fintype ι]

variable {s x z : R} {B : ι → R} {K : Finset R} {P : Param}

theorem isolate (h : Pending s B (insert z K) z) :
    ∃ P : Param, Pending s B K (ev s (factor P) * z) := by
  obtain ⟨u,v,hu,hv,eqn⟩ := h
  obtain ⟨P,w,hw,read⟩ := split_out hv
  refine ⟨P,u,w,hu,hw,?_⟩
  rw [read] at eqn
  calc
    _ = z - s * (ev s P * z) := by rw [factor_eval]; ring
    _ = u + s*(w + ev s P*z) - s*(ev s P*z) :=
      congrArg (fun t => t - s*(ev s P*z)) eqn
    _ = _ := by ring

theorem remove (one : Pending s B K (ev s P * z))
    (h : Pending s B (insert z K) x) : Pending s B K (ev s P * x) := by
  obtain ⟨d,e,hd,he,ez⟩ := one
  obtain ⟨u,v,hu,hv,ex⟩ := h
  obtain ⟨Q,w,hw,read⟩ := split_out hv
  refine ⟨ev s P * u + s*(ev s Q*d),ev s P * w + s*(ev s Q*e),
    .add (Made.scale P hu) (Made.free (Made.scale Q hd)),
    .add (.scale P hw) (.free (.scale Q he)),?_⟩
  calc
    _ = ev s P*u + s*(ev s P*w) + s*ev s Q*(ev s P*z) := by rw [ex,read]; ring
    _ = _ := by rw [ez]; ring

theorem undo (hx : SpanP s K x)
    (h : Pending s B K (ev s (factor P) * x)) : Pending s B K x := by
  obtain ⟨u,v,hu,hv,e⟩ := h
  refine ⟨u,v + ev s P*x,hu,.add hv (.scale P hx),?_⟩
  calc
    _ = ev s (factor P)*x + s*(ev s P*x) := by rw [factor_eval]; ring
    _ = _ := by rw [e,mul_add,add_assoc]

theorem drop_pool (K : Finset R) (step : ∀ x, SpanP s K x → Pending s B K x) :
    ∃ Q : Param, ev (0:ℂ) Q = 1 ∧ ∀ x, SpanP s K x → Made s B (ev s Q * x) := by
  induction K using Finset.induction_on with
  | empty =>
    refine ⟨1,map_one _,?_⟩
    intro x hx
    rw [empty_span hx,mul_zero]
    exact Made.zero _ _
  | @insert z K _ ih =>
    obtain ⟨P,one⟩ := isolate (step z (.basic (Finset.mem_insert_self _ _)))
    have rest (x : R) (hx : SpanP s K x) : Pending s B K x :=
      undo hx (remove one (step x (enlarge z hx)))
    obtain ⟨Q,hQ,small⟩ := ih rest
    refine ⟨Q * factor P,by rw [map_mul,hQ,factor_zero,one_mul],?_⟩
    intro x hx
    obtain ⟨u,v,hu,hv,read⟩ := remove one (step x hx)
    rw [map_mul,mul_assoc,read,mul_add,mul_left_comm (ev s Q) s]
    exact (Made.scale Q hu).add (Made.free (small v hv))

end Plane.Interior.Spread.FibreBasis
end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
end
