module

public import RFT21RecurrenceBaseInterface

public section

/- Both endpoints keep all m products, including the one that
   becomes zero. Compare the actual field algebra on every generator. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Deletion.Recurrence
open scoped BigOperators Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Koszul Residual
open Readback (slot slot_ext)
namespace Step
variable (D : Step ι)

/-- Recurrence algebra with parameter fixed at the chosen scalar. -/
abbrev K (c : ℂ) := RawRing ι ⧸ D.closed c
/-- Weighted graph algebra at that scalar. -/
abbrev W (c : ℂ) := Coords D.V D.o (D.u c)
/-- Universal primal coordinates of the specialized graph. -/
abbrev x (c : ℂ) := Universal.x D.V D.o (D.u c)
/-- Universal dual coordinates of the specialized graph. -/
abbrev d (c : ℂ) := Universal.d D.V D.o (D.u c)

variable (c : ℂ)

theorem allowed (hc : c = 0 ∨ c = 1) : D.den c ≠ 0 := by
  rcases hc with rfl | rfl
  · exact (endpoints D.ok D.o D.e).1
  · exact (endpoints D.ok D.o D.e).2

theorem fixed_finite (hc : c = 0 ∨ c = 1) : Module.Finite ℂ (D.W c) :=
  coords_finite (stage_of_product (u:=D.u c) D.ne D.col D.live
    ⟨((D.den c)⁻¹),inv_mul_cancel₀ (D.allowed c hc)⟩)

theorem solution_at : Solution D (slot (D.closed c)) :=
  D.solution _ (within _ _)

theorem closed_b (hc : c = 0 ∨ c = 1) :
    b (slot (D.closed c)) = algebraMap ℂ (D.K c) ((D.den c)⁻¹) := by
  let a := Parameter.constants (D.K c)
  have h := (D.solution_at c).door
  have p : s (slot (D.closed c)) = a c := D.closed_s c
  change b (slot (D.closed c)) * Parameter.product D.o D.e D.w
    (s (slot (D.closed c))) = 1 at h
  rw [p,← Parameter.natural] at h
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

/-- Values of the recurrence variables in the specialized graph algebra. -/
@[expose] def put : Vars ι → D.W c
  | .inl false => algebraMap ℂ (D.W c) c
  | .inl true => algebraMap ℂ (D.W c) ((D.den c)⁻¹)
  | .inr (.inl i) => D.x c i
  | .inr (.inr i) => D.d c i

theorem put_rows (hc : c = 0 ∨ c = 1) : Solution D (D.put c) := by
  have h := Universal.rows D.V D.o (D.u c)
  let a := Parameter.constants (D.W c)
  refine ⟨?_,h.linear,h.anchor,?_⟩
  · change a ((D.den c)⁻¹) * Parameter.product D.o D.e D.w (a c) = 1
    rw [← Parameter.natural,← map_mul,inv_mul_cancel₀ (D.allowed c hc),map_one]
  · intro i
    exact (h.rows i).trans (D.u_map a c i)

end Step
end Deletion.Recurrence
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
end
