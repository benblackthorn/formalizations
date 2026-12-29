module

public import RFT41C14SweepPath

public section

/- Factor extraction uses the exact singleton charges and all
   original imbalanced subsets in the product. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Deletion.Sweep
open scoped Classical
open Recurrence

variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Plan
variable (D : Plan ι) {A : Type*} [CommRing A] [Algebra ℂ A]

theorem safe_at (v : A) (h : Support.UnitAt (D.den v)) : Support.Safe D.V (D.u v) := by
  have hit (H : Finset ι) (nz : (∑ i ∈ H, D.w i) ≠ 0) :
      Support.UnitAt (∑ i ∈ H, D.u v i) := by
    obtain ⟨y,hy⟩ := h
    refine ⟨y * (∏ J ∈ D.paid.erase H, ∑ i ∈ J, D.u v i),?_⟩
    rw [mul_assoc,mul_comm _ (∑ i ∈ H, D.u v i),
      Finset.mul_prod_erase D.paid (fun J => ∑ i ∈ J, D.u v i) ((D.mem_paid H).mpr nz)]
    exact hy
  constructor
  · intro i
    simpa only [Finset.sum_singleton] using
      hit {i} (by rw [Finset.sum_singleton]; exact D.nz i)
  · intro H hn hp
    by_cases z : (∑ i ∈ H, D.w i) = 0
    · exact Or.inr (Support.blocked D.total D.no H hn hp z)
    · exact Or.inl (hit H z)

theorem safe_finite (v : A) (h : Support.UnitAt (D.den v)) :
    Module.Finite A (Coords D.V D.o (D.u v)) :=
  Support.coords_finite (o:=D.o) (D.safe_at v h) (D.balanced v)

end Plan
end Deletion.Sweep
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
