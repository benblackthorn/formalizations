module

public import RFT21SquareRows
public import RFT21CapRead
public import RFT21IntervalInductionInterface

public section

/- Every complex-linear functional on the ACTUAL dual of the time
   coordinates is evaluation at a time vector. The zero tests use
   the original positive Fourier sign. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Readback
open Cap Deletion Deletion.Interval
open scoped Classical

variable (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [DecidableEq G] in
theorem vanish_span (J : Finset (Label G)) (x : G → ℂ)
    (z : ∀ i ∈ J, literal G i x = 0) {f : Test G} (mem : f ∈ block (literal G) J) :
    f x = 0 := by
  unfold block at mem
  refine Submodule.span_induction (p:=fun a _ => a x = 0) ?_ ?_ ?_ ?_ mem
  · rintro _ ⟨i,hi,rfl⟩
    exact z i hi
  · rfl
  · intro a b _ _ ha hb
    change a x + b x = 0
    rw [ha,hb,add_zero]
  · intro c a _ ha
    change c * a x = 0
    rw [ha,mul_zero]

end Readback
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
