module

public import RFT21RecurrenceStepInterface
public import RFT21ResidualIdealsInterface

public section

/- The base and every graph row are read from the same polynomial
   variables, before and after either endpoint ideal is imposed. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Deletion.Recurrence
open scoped BigOperators Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Koszul Residual
open Readback (slot slot_ext)
namespace Step
variable (D : Step ι)

/-- Recurrence equations evaluated on the polynomial variables. -/
abbrev listed : Rules ι → RawRing ι := D.row MvPolynomial.X
/-- Ideal of all recurrence equations before specialization. -/
abbrev J := Residual.rows D.listed
/-- Coordinate algebra of the recurrence system. -/
abbrev B := RawRing ι ⧸ D.J
/-- Polynomial setting the interpolation variable equal to the chosen scalar. -/
abbrev finalRow (c : ℂ) : RawRing ι :=
  MvPolynomial.X (.inl false) - algebraMap ℂ (RawRing ι) c
/-- Recurrence ideal with the parameter equation adjoined. -/
abbrev closed (c : ℂ) := enlarge D.J (finalRow (ι:=ι) c)

variable {R T : Type} [CommRing R] [Algebra ℂ R] [CommRing T] [Algebra ℂ T]

theorem u_map (f : R →ₐ[ℂ] T) (z : R) (i : ι) : f (D.u z i) = D.u (f z) i := by
  simp only [u,segment,map_add,map_sub,map_mul,map_one,f.commutes]

theorem mapped (f : RawRing ι →ₐ[ℂ] R) (i : Rules ι) :
    f (D.listed i) = D.row (fun k => f (MvPolynomial.X k)) i := by
  rcases i with _ | (j | j)
  · rw [listed,row,row,map_sub,map_mul,Parameter.natural,map_one]
  · rw [listed,row,row,mixed_map]; rfl
  · by_cases h : j = D.o
    · rw [listed,row,row,ite_eq_left h,ite_eq_left h,map_sub,map_one]
    · rw [listed,row,row,ite_eq_right h,ite_eq_right h,map_sub,map_mul,u_map]

theorem solution (K : Ideal (RawRing ι)) (le : D.J ≤ K) :
    Solution D (slot K) := by
  apply (system D _).mp
  intro i
  exact (D.mapped (Ideal.Quotient.mkₐ ℂ K) i).symm.trans
    (vanish K (le (Residual.hit D.listed i)))

theorem closed_s (c : ℂ) :
    s (slot (D.closed c)) = algebraMap ℂ (RawRing ι ⧸ D.closed c) c := by
  let j := Ideal.Quotient.mkₐ ℂ (D.closed c)
  have z : j (finalRow (ι:=ι) c) = 0 := vanish _ (extra D.J _)
  rw [finalRow,map_sub,j.commutes,sub_eq_zero] at z
  exact z

omit [Fintype ι] [DecidableEq ι] in
theorem from_slots (K : Ideal (RawRing ι)) (t : Vars ι → R)
    (le : K ≤ RingHom.ker (MvPolynomial.aeval t).toRingHom) :
    ∃ g : RawRing ι ⧸ K →ₐ[ℂ] R, ∀ i, g (slot K i) = t i := by
  obtain ⟨g,hg⟩ := extendHom K (MvPolynomial.aeval t) (fun _ h => le h)
  refine ⟨g,?_⟩
  intro i
  rw [slot,hg,MvPolynomial.aeval_X]

theorem kill {t : Vars ι → R} (sol : Solution D t) :
    D.J ≤ RingHom.ker (MvPolynomial.aeval t).toRingHom := by
  apply Residual.bound_rows
  intro i
  let a : RawRing ι →ₐ[ℂ] R := MvPolynomial.aeval t
  change a (D.listed i) = 0
  have read : (fun j => a (MvPolynomial.X j)) = t := by
    funext j
    unfold a
    rw [MvPolynomial.aeval_X]
  rw [mapped,read]
  exact (D.system t).mpr sol i

end Step
end Deletion.Recurrence
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
end
