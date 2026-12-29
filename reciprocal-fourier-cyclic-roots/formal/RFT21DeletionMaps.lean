module

public import RFT21DeletionSlots

public section

/- Two quotient maps with their untrimmed generator values. The
   distinguished mark is the original time index 0. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Readback
open Pencil
open scoped Classical

variable (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
variable {R : Type*} [CommRing R] [Algebra ℂ R]

omit [DecidableEq G] in
theorem kill_full {u d : Label G → R}
    (h : Deletion.Graph (space G) (origin G) (central G) u d)
    (k : Deletion.Address (space G)) :
    MvPolynomial.aeval (Sum.elim u d)
      (Deletion.equation (space G) (origin G) (central G) k) = 0 := by
  cases k with
  | inl a =>
    cases a with
    | none =>
      simp only [Deletion.equation,map_sub,MvPolynomial.aeval_X,map_one,sub_eq_zero]
      exact h.anchor
    | some i =>
      simp only [Deletion.equation,map_sub,map_mul,MvPolynomial.aeval_X,
        MvPolynomial.aeval_C,sub_eq_zero]
      exact h.rows i
  | inr a =>
    cases a with
    | inl c =>
      simp only [Deletion.equation,map_sum,map_mul,MvPolynomial.aeval_C,MvPolynomial.aeval_X]
      simpa only [Algebra.smul_def, Algebra.algebraMap_self_apply, Sum.elim_inl] using
        h.linear.left c.val c.property
    | inr v =>
      simp only [Deletion.equation,map_sum,map_mul,MvPolynomial.aeval_C,MvPolynomial.aeval_X]
      simpa only [Algebra.smul_def, Algebra.algebraMap_self_apply, Sum.elim_inr] using
        h.linear.right v

/-- Map expressing enlarged graph coordinates in the original algebra. -/
def down : Whole G →ₐ[ℂ] idealScheme G := by
  let f : Deletion.Raw (Label G) ℂ →ₐ[ℂ] idealScheme G :=
    MvPolynomial.aeval (Sum.elim (forms G (X G)) (against G (Z G)))
  have kill : full G ≤ RingHom.ker f.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact kill_full G (graph_up G (original_rows G)) i
  exact Ideal.Quotient.liftₐ (R₁:=ℂ) (full G) f (fun _ hu => kill hu)

/-- Map recovering original coordinates from the enlarged graph. -/
def up : idealScheme G →ₐ[ℂ] Whole G :=
  evaluate G (time G (U G)) (unscale G (D G))
    ((graph_iff G _ _).mpr (graph_down G (full_rows G)))

theorem down_slot (i : Label G ⊕ Label G) :
    down G (slot (full G) i) = Sum.elim (forms G (X G)) (against G (Z G)) i := by
  change MvPolynomial.aeval (Sum.elim (forms G (X G)) (against G (Z G)))
    (MvPolynomial.X i : Deletion.Raw (Label G) ℂ) = _
  rw [MvPolynomial.aeval_X]

theorem up_slot (i : G ⊕ G) : up G (slot (original G) i) =
    Sum.elim (time G (U G)) (unscale G (D G)) i := by
  change MvPolynomial.aeval (Sum.elim (time G (U G)) (unscale G (D G)))
    (MvPolynomial.X i : MvPolynomial (G ⊕ G) ℂ) = _
  rw [MvPolynomial.aeval_X]

theorem down_U (i : Label G) : down G (U G i) = forms G (X G) i :=
  down_slot G (.inl i)

theorem down_D (i : Label G) : down G (D G i) = against G (Z G) i :=
  down_slot G (.inr i)

theorem up_X (g : G) : up G (X G g) = time G (U G) g := up_slot G (.inl g)

theorem up_Z (g : G) : up G (Z G g) = unscale G (D G) g := up_slot G (.inr g)

end Readback
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
