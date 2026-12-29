module

public import RFT41C14SweepOver

public section

/- Both endpoints keep all m products, including the anchor
   product recovered by the total charge. Compare the actual field algebra on every generator. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Deletion.Sweep
open scoped Classical
open Recurrence

variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Koszul Residual
open Readback (slot slot_ext)
namespace Plan
variable (D : Plan ι)

/-- Sweep quotient specialized at the chosen parameter. -/
abbrev K (c : ℂ) := RawRing ι ⧸ D.closed c
/-- Graph algebra formed with the specialized sweep weights. -/
abbrev W (c : ℂ) := Coords D.V D.o (D.u c)
/-- Universal primal coordinates of the sweep fibre. -/
abbrev x (c : ℂ) := Universal.x D.V D.o (D.u c)
/-- Universal dual coordinates of the sweep fibre. -/
abbrev d (c : ℂ) := Universal.d D.V D.o (D.u c)

variable (c : ℂ)

theorem fixed_finite (hc : c = 0 ∨ c = 1) : Module.Finite ℂ (D.W c) :=
  D.safe_finite c ⟨_,inv_mul_cancel₀ (D.allowed c hc)⟩

theorem solution_at : Solution D (slot (D.closed c)) :=
  D.solution _ (within _ _)

theorem closed_b (hc : c = 0 ∨ c = 1) :
    b (slot (D.closed c)) = algebraMap ℂ (D.K c) ((D.den c)⁻¹) := by
  let a := Parameter.constants (D.K c)
  have h := (D.solution_at c).door
  have p : s (slot (D.closed c)) = a c := D.closed_s c
  change b (slot (D.closed c)) * D.den
    (s (slot (D.closed c))) = 1 at h
  rw [p,← D.natural] at h
  change _ = a ((D.den c)⁻¹)
  calc
    _ = b (slot (D.closed c)) * (a (D.den c) * a ((D.den c)⁻¹)) := by
      rw [← map_mul,mul_inv_cancel₀ (D.allowed c hc),map_one,mul_one]
    _ = _ := by rw [← mul_assoc,h,one_mul]

theorem field_rows :
    Graph D.V D.o (D.u c) (l (slot (D.closed c))) (r (slot (D.closed c))) := by
  have h := D.solution_at c
  refine ⟨h.lin,h.anchor,?_⟩
  intro i
  let a := Parameter.constants (D.K c)
  have p : s (slot (D.closed c)) = a c := D.closed_s c
  change _ = a (D.u c i)
  rw [u_map,← p]
  exact h.pairs i

/-- Assignment of all sweep variables in the specialized graph. -/
@[expose] def put : Vars ι → D.W c
  | .inl false => algebraMap ℂ (D.W c) c
  | .inl true => algebraMap ℂ (D.W c) ((D.den c)⁻¹)
  | .inr (.inl i) => D.x c i
  | .inr (.inr i) => D.d c i

theorem put_rows (hc : c = 0 ∨ c = 1) : Solution D (D.put c) := by
  have h := Universal.rows D.V D.o (D.u c)
  let a := Parameter.constants (D.W c)
  refine ⟨?_,h.linear,h.anchor,?_⟩
  · change a ((D.den c)⁻¹) * D.den (a c) = 1
    rw [← D.natural,← map_mul,inv_mul_cancel₀ (D.allowed c hc),map_one]
  · intro i
    exact (h.rows i).trans (D.u_map a c i)

end Plan
end Deletion.Sweep
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
