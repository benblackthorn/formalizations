module

public import Cyc22EraseDegreePriceInterface
public import Mathlib.Data.Fintype.Sum

public section

/- Actual positive coordinates over any receiving algebra. Read the
   two sets of annihilator rows by the original time pulses. -/
noncomputable section
namespace Cyc22.LengthInterface.Nonresonant
open Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
open Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint.Deletion
open scoped BigOperators Classical

variable (q : ℂ)
variable {R : Type*} [CommRing R] [Algebra ℂ R]

/-- Time and Fourier forms combined on the two parts of the mark set. -/
@[expose] def forms (x : G → R) : Mark → R :=
  Sum.elim x (fun j : G => ∑ i : G, coeff q j i • x i)

/-- Time restriction of a vector indexed by all marks. -/
@[expose] def readTime (u : Mark → R) (i : G) := u (.inl i)

/-- Time component plus the Fourier contribution to a differential. -/
@[expose] def differential (d : Mark → R) (i : G) :=
  d (.inl i) + ∑ j : G, coeff q j i • d (.inr j)

theorem forms_scalar (x : G → ℂ) : forms q x = embed q x := funext fun s => by
  cases s <;> rfl

theorem expand (x : G → R) (s : Mark) :
    forms q x s = ∑ i : G, embed q (Cap.pulse G i) s • x i := by
  cases s with
  | inl k =>
    change x k = ∑ i : G, Cap.pulse G i k • x i
    rw [Finset.sum_eq_single_of_mem (f:=fun i => Cap.pulse G i k • x i)
      k (Finset.mem_univ _) (fun i _ h => by simp [Cap.pulse,Ne.symm h])]
    simp [Cap.pulse]
  | inr j =>
    simp only [pulse_at]; rfl

/-- Relation row with negative Fourier coefficients in the time positions. -/
@[expose] def row (j : G) : Mark → ℂ :=
  Sum.elim (fun i : G => -(coeff q j i)) (fun k => if k = j then 1 else 0)

theorem row_read (j : G) (u : Mark → R) :
    (∑ s, row q j s • u s) = u (.inr j) - forms q (readTime u) (.inr j) := by
  rw [Fintype.sum_sum_type]
  change (∑ i : G, (-(coeff q j i)) • u (.inl i)) +
    (∑ k : G, (if k = j then (1:ℂ) else 0) • u (.inr k)) = _
  rw [Finset.sum_eq_single_of_mem
    (f:=fun k : G => (if k = j then (1:ℂ) else 0) • u (.inr k))
    j (Finset.mem_univ _) (fun k _ h => by rw [ite_eq_right h,zero_smul]),
    ite_eq_left rfl,one_smul]
  simp only [neg_smul,Finset.sum_neg_distrib]
  rw [add_comm,sub_eq_add_neg]; rfl

theorem row_off (j : G) : off (V q) (row q j) := by
  intro v
  obtain ⟨p,hp⟩ := v.property
  rw [← hp]
  have h := row_read q j (embed q p)
  change (∑ s, row q j s * embed q p s) =
    embed q p (.inr j) - forms q p (.inr j) at h
  rwa [forms_scalar,sub_self] at h

end Cyc22.LengthInterface.Nonresonant
end
