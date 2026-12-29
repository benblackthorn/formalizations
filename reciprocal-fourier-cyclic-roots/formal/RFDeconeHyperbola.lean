module

public import RFDeconeMoving

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.LocalChart

variable {I E ι : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {D : Circuit I E} (P : Frame D)
  [Fintype ι] (b : Module.Basis ι ℂ P.T) {S : Type*} [CommRing S] [Algebra ℂ S]

/-- Recover an inverse using the negative reciprocal of the circuit weight sum. -/
noncomputable abbrev invFrom (C : Circuit I E) (w : I → ℂ) (r : S) :=
  algebraMap ℂ S (-(∑ i ∈ C.R, w i)⁻¹) * r

theorem hyperbola (C : Circuit I E) (w : I → ℂ) (hw : ∑ i ∈ C.R, w i ≠ 0)
    (s N : S) (hr : algebraMap ℂ S (∑ i ∈ C.R, w i) + s * N = 0) :
    s * invFrom C w N = 1 := by
  let a := ∑ i ∈ C.R, w i
  have he : s * N = -algebraMap ℂ S a := eq_neg_of_add_eq_zero_left
    ((add_comm _ _).trans hr)
  calc
    _ = algebraMap ℂ S (-a⁻¹) * (s * N) := by unfold invFrom; dsimp only [a]; ring
    _ = 1 := by
      rw [he, ← map_neg, ← map_mul, neg_mul_neg, inv_mul_cancel₀ hw, map_one]

theorem both_units (w : I → ℂ) (hw : ∑ i ∈ D.R, w i ≠ 0) (s : S) (x : ι → S)
    (d : I → S) (hr : radialRow P b w s x d = 0) :
    s * invFrom D w (normalRow P b w x d) = 1 ∧
      normalRow P b w x d * invFrom D w s = 1 := by
  refine ⟨hyperbola D w hw _ _ hr, hyperbola D w hw _ _ ?_⟩
  rw [mul_comm (normalRow P b w x d)]
  exact hr

/-- Combine the radial, guard, tangential and inverse variables into one assignment. -/
abbrev pack (s g : S) (x : ι → S) (d : I → S) : Index I ι → S :=
  Sum.elim (fun tag : Bool => if tag then g else s) (Sum.elim x d)

omit [Fintype I] [DecidableEq I] [Fintype ι] [CommRing S] [Algebra ℂ S] in
theorem pack_read (z : Index I ι → S) :
    pack (radial z) (guardInv z) (coords z) (invs z) = z := by
  funext j
  rcases j with (tag | (k | i))
  · cases tag <;> rfl
  · rfl
  · rfl

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.LocalChart
