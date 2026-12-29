module

public import RFEscapeLimits
public import RFEscapeScaled

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Escape

open Module Filter Topology

variable {I E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {D : Circuit I E} (P : Frame D)
  {Λ : Type*} {l : Filter Λ} {η : Λ → I → ℂ} {z : Λ → E}

theorem tail_limit (h : Approach D.ell D.w P.u l η z) (y : E) :
    Tendsto (fun k => tail D (η k) (z k) y) l (𝓝 (tail D D.w P.u y)) := by
  refine tendsto_finsetSum (f := fun j k => η k j * (D.ell j y / D.ell j (z k)))
    (a := fun j => D.w j * (D.ell j y / D.ell j P.u)) D.Rᶜ ?_
  intro j hj
  exact (h.weight j).mul (tendsto_const_nhds.div (h.point (D.ell j)) (P.outside j hj))

/-- No incident pole can vanish on a second scale. This follows from
the original equations along any converging net, before any blow-up. -/
theorem ratio (h : Approach D.ell D.w P.u l η z) (i : I) (hi : i ∈ D.R) :
    Tendsto (fun k => D.row P.a (z k) / D.row i (z k)) l (𝓝 1) := by
  by_cases he : i = P.a
  · subst i
    apply tendsto_const_nhds.congr'
    exact h.solution.mono fun k hk =>
      (div_self (mt (D.row_zero P.a P.anchor (z k)).mp (hk.1 P.a))).symm
  obtain ⟨y, hone, hoff, hw⟩ := pair_vector P i hi he
  have hs : Tendsto
      (fun k => -(η k P.a * D.row P.a y) - D.row P.a (z k) * tail D (η k) (z k) y) l
      (𝓝 (-(D.w P.a * D.row P.a y) - D.row P.a P.u * tail D D.w P.u y)) :=
    ((h.weight P.a).mul tendsto_const_nhds).neg.sub
      ((h.point (D.row P.a)).mul (tail_limit P h y))
  have hneg : D.w i = -(D.w P.a * D.row P.a y) := eq_neg_iff_add_eq_zero.mpr hw
  rw [P.origin P.a P.anchor, zero_mul, sub_zero, ← hneg] at hs
  apply (tendsto_mul_iff_of_ne_zero (h.weight i) (D.w_ne i)).mp
  rw [one_mul]
  apply hs.congr'
  exact h.solution.mono fun k hk =>
    (pair_relation P (η k) (z k) y hk.1 hk.2 i hi he hone hoff).symm

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Escape
