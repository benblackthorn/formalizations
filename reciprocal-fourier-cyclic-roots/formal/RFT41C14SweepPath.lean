module

public import RFT41C14SafeAtZero

public section

/- The entire parameter line keeps the old labels. Invert just the
   charges that are nonzero at the central endpoint. The other cuts
   are controlled by the actual pair of supports, not by an extra
   endpoint inverse. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Deletion.Sweep
open scoped Classical
open Recurrence

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Subspace and anchor with balanced initial weights and an admissible target. -/
structure Plan (ι : Type) [Fintype ι] [DecidableEq ι] where
  /-- Subspace fixed throughout the weight sweep. -/
  V : Submodule ℂ (ι → ℂ)
  /-- Normalized coordinate of the sweep. -/
  o : ι
  /-- Initial weights at the start of the segment. -/
  w : ι → ℂ
  /-- Admissible weights at the end of the segment. -/
  target : ι → ℂ
  total : ∑ i, w i = 0
  nz : ∀ i, w i ≠ 0
  no : Support.NoPair V w
  ok : Admissible target

namespace Plan
variable (D : Plan ι) {A B : Type*} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]

/-- Subsets with nonvanishing initial weight sum. -/
@[expose] def paid : Finset (Finset ι) := Finset.univ.filter (fun H => (∑ i ∈ H, D.w i) ≠ 0)

theorem mem_paid (H : Finset ι) : H ∈ D.paid ↔ (∑ i ∈ H, D.w i) ≠ 0 := by
  simp [paid]

/-- Linear interpolation between initial and target weights. -/
@[expose] def u (v : A) (i : ι) : A :=
  (1-v) * algebraMap ℂ A (D.w i) + v * algebraMap ℂ A (D.target i)

/-- Product of the interpolated sums over the selected subsets. -/
@[expose] def den (v : A) : A := ∏ H ∈ D.paid, ∑ i ∈ H, D.u v i

theorem u_map (f : A →ₐ[ℂ] B) (v : A) (i : ι) : f (D.u v i) = D.u (f v) i := by
  simp only [u,map_add,map_sub,map_mul,map_one,f.commutes]

theorem natural (f : A →ₐ[ℂ] B) (v : A) : f (D.den v) = D.den (f v) := by
  simp only [den,map_prod,map_sum,u_map]

theorem start : D.u (0 : ℂ) = D.w := by
  funext i
  simp only [u,sub_zero,one_mul,zero_mul,add_zero]; rfl

theorem finish : D.u (1 : ℂ) = D.target := by
  funext i
  simp only [u,sub_self,zero_mul,one_mul,zero_add]; rfl

theorem balanced (v : A) : (∑ i, D.u v i) = 0 := by
  simp only [u,Finset.sum_add_distrib,← Finset.mul_sum,← map_sum,
    D.total,D.ok.1,map_zero,mul_zero,add_zero]

theorem allowed (c : ℂ) (hc : c = 0 ∨ c = 1) : D.den c ≠ 0 := by
  unfold den
  apply Finset.prod_ne_zero_iff.mpr
  intro H hh
  have nz := (D.mem_paid H).mp hh
  rcases hc with rfl | rfl
  · rw [start]
    exact nz
  · rw [finish]
    apply D.ok.2 H
    · by_contra empty
      have eq : H = ∅ := by
        ext i
        exact ⟨fun hi => False.elim (empty ⟨i,hi⟩),by simp⟩
      exact nz (by rw [eq,Finset.sum_empty])
    · intro eq
      exact nz (by rw [eq,D.total])

end Plan
end Deletion.Sweep
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
