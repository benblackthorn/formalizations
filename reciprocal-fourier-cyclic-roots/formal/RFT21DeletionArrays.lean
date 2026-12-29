module

public import RFT21DeletionSpace

public section

/- Recover both labelled arrays over arbitrary complex algebras.
   No x_i or frequency coefficient is divided out. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Readback
open Pencil
open scoped Classical

variable (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
variable {R : Type*} [CommRing R] [Algebra ℂ R]

/-- Coefficients of the relation defining the selected Fourier mode. -/
def test (χ : AddChar G ℂ) : Label G → ℂ :=
  Sum.elim (fun g => -(χ g)) (fun ψ => if ψ = χ then 1 else 0)

omit [DecidableEq G] in
theorem test_sum (χ : AddChar G ℂ) (u : Label G → R) :
    (∑ i, test G χ i • u i) = u (.inr χ) - forms G (time G u) (.inr χ) := by
  rw [Fintype.sum_sum_type]
  change (∑ g, (-(χ g)) • u (.inl g)) +
    (∑ ψ : AddChar G ℂ, (if ψ = χ then (1 : ℂ) else 0) • u (.inr ψ)) =
    u (.inr χ) - (∑ g, algebraMap ℂ R (χ g) * u (.inl g))
  rw [Finset.sum_eq_single_of_mem
    (f:=fun ψ => (if ψ = χ then (1 : ℂ) else 0) • u (.inr ψ))
    χ (Finset.mem_univ _) (fun _ _ h => by rw [ite_eq_right h,zero_smul]),
    ite_eq_left rfl,one_smul]
  simp only [Algebra.smul_def, map_neg, neg_mul, Finset.sum_neg_distrib]
  rw [add_comm,sub_eq_add_neg]

omit [DecidableEq G] in
theorem test_off (χ : AddChar G ℂ) : Deletion.off (space G) (test G χ) := by
  intro v
  obtain ⟨p,hp⟩ := picked G v
  rw [← hp]
  have a := test_sum G χ (forms G p)
  change (∑ i, test G χ i * forms G p i) =
    forms G p (.inr χ) - forms G p (.inr χ) at a
  exact a.trans (sub_self _)

theorem dual_at (g : G) (d : Label G → R) :
    (∑ i, forms G (Cap.pulse G g) i • d i) = gradient G d g := by
  rw [Fintype.sum_sum_type]
  change (∑ t : G, Cap.pulse G g t • d (.inl t)) +
    (∑ χ : AddChar G ℂ, forms G (Cap.pulse G g) (.inr χ) • d (.inr χ)) = _
  rw [Finset.sum_eq_single_of_mem (f:=fun t => Cap.pulse G g t • d (.inl t))
    g (Finset.mem_univ _) (fun t _ h => by simp [Cap.pulse,h])]
  have at_g : Cap.pulse G g g = 1 := by simp [Cap.pulse]
  simp only [at_g, pulse_frequency, Algebra.smul_def, map_one, one_mul]
  rfl

theorem recover_arrays {u d : Label G → R}
    (h : Deletion.LinearRows (space G) u d) :
    forms G (time G u) = u ∧ against G (unscale G d) = d := by
  constructor
  · funext i
    cases i with
    | inl g => rfl
    | inr χ =>
      have a := h.left _ (test_off G χ)
      rw [test_sum,sub_eq_zero] at a
      exact a.symm
  · apply against_unscale
    intro g
    rw [← dual_at]
    exact h.right ⟨_,member G (Cap.pulse G g)⟩

/-- Label of the group origin in the enlarged coordinate set. -/
abbrev origin : Label G := Sum.inl 0

theorem graph_up {x z : G → R} (h : GraphRows G (stamp G) x z) :
    Deletion.Graph (space G) (origin G) (central G) (forms G x) (against G z) :=
  ⟨linear G x z,h.1,h.2⟩

theorem graph_down {u d : Label G → R}
    (h : Deletion.Graph (space G) (origin G) (central G) u d) :
    GraphRows G (stamp G) (time G u) (unscale G d) := by
  obtain ⟨hx,hd⟩ := recover_arrays G h.linear
  refine ⟨h.anchor,?_⟩
  intro i
  rw [hx,hd]
  exact h.rows i

end Readback
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
