module

public import RFT31TwinStatement
public import RFT31EdgeScale

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Twin

open BoundaryFibre

variable {I K : Type} [Fintype I] [Fintype K]
  {A B : K → I → ℂ} {w : K → ℂ} {o : I} {x : I → ℂ}
  {k l : K} {q : Slots I}

theorem dualSwap (hd : dual A B) : dual B A := by
  intro x y
  simpa only [mul_comm] using hd y x

omit [Fintype K] in
theorem inverseFibre (hx : x ∈ fibre A B w o) : inverse x ∈ fibre B A w o := by
  refine ⟨by rw [inverse,hx.1,inv_one],fun i => inv_ne_zero (hx.2.1 i),?_⟩
  intro j
  have hi : inverse (inverse x) = x := by funext i; exact inv_inv _
  rw [profile,hi,mul_comm]
  exact hx.2.2 j

omit [Fintype K] in
theorem lift (hx : x ∈ fibre A B w o) :
    ∃ (c d : ℂ), c ≠ 0 ∧ d ≠ 0 ∧ (c • x,d • inverse x) ∈ joint A B w o := by
  obtain ⟨c,hc,ha⟩ := has_representative hx
  obtain ⟨d,hd,hb⟩ := has_representative (inverseFibre hx)
  have ht (i : I) : (c • x) i * (d • inverse x) i = c*d := by
    change c * x i * (d * (x i)⁻¹) = c*d
    rw [mul_mul_mul_comm, mul_inv_cancel₀ (hx.2.1 i), mul_one]
  refine ⟨c,d,hc,hd,subset_closure ha,subset_closure hb,
    fun i => (ht i).trans (ht o).symm,?_⟩
  intro k
  change read A (c • x) k * read B (d • inverse x) k =
    ((c • x) o * (d • inverse x) o) * w k
  rw [read_scale,read_scale,ht,mul_mul_mul_comm]
  exact congrArg (fun t => c*d*t) (hx.2.2 k)

end Legendre.Kary.Signed.Laurent.FourierNewton.Twin
