module

public import RFT21PencilChart

public section

/- The ideal fibre: time charges -N, trivial character 1, all
   nontrivial characters N+1. No unit or balance hypotheses remain. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Pencil
open scoped Classical

variable (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Central weights on time and character labels. -/
@[expose] def central : Label G → ℂ :=
  Sum.elim (fun _ => -(Fintype.card G : ℂ)) (idealPowers G)

omit [DecidableEq G] in
theorem ideal_one : idealPowers G = negativePowers G 1 := by
  funext χ
  by_cases hz : χ = 0 <;> simp [idealPowers,negativePowers,hz]

omit [DecidableEq G] in
theorem central_total : (∑ i, central G i) = 0 := by
  rw [Fintype.sum_sum_type]
  change (∑ _g : G, -(Fintype.card G : ℂ)) + ∑ χ, idealPowers G χ = 0
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,ideal_one,weight_read,
    Finset.card_univ,AddChar.card_eq,ite_eq_left (Finset.mem_univ _)]
  simp only [Complex.ofReal_one]
  ring

variable {R : Type*} [CommRing R] [Algebra ℂ R]

/-- Image of a central weight in the coefficient algebra. -/
@[expose] def stamp (i : Label G) : R := algebraMap ℂ R (central G i)

omit [DecidableEq G] in
theorem central_time (x z : G → R) (g : G) :
    forms G x (.inl g) * against G z (.inl g) = stamp G (.inl g) ↔
    x g * z g = 1 := by
  let c : ℂ := -(Fintype.card G : ℂ)
  change x g * (algebraMap ℂ R c * z g) = algebraMap ℂ R c ↔ _
  rw [mul_left_comm]
  constructor
  · intro h
    apply scalar_cancel (neg_ne_zero.mpr (order_ne G))
    exact h.trans (mul_one _).symm
  · intro h
    rw [h,mul_one]

end Pencil
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
