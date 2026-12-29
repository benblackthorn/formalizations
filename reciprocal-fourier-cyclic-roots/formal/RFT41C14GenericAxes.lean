module

public import RFT41C14GenericPrice

public section

/- Actual positive coordinates over any receiving algebra. Read the
   two sets of annihilator rows by the original time pulses. -/
noncomputable section
namespace RF.T41.Fourteen.PhysicalLength.Nonresonant
open Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
open Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint.Deletion
open scoped Classical

variable (q : ℂ)
variable {R : Type*} [CommRing R] [Algebra ℂ R]

/-- Time readings and Fourier sums of a length-fourteen vector. -/
@[expose] def forms (x : Key → R) : Mark → R :=
  Sum.elim x (fun j : Key => ∑ i : Key, q^(j.val*i.val) • x i)

/-- Time coordinates extracted from the joint reading. -/
@[expose] def readTime (u : Mark → R) (i : Key) := u (.inl i)

/-- Time term plus Fourier synthesis of the frequency terms. -/
@[expose] def differential (d : Mark → R) (i : Key) :=
  d (.inl i) + ∑ j : Key, q^(j.val*i.val) • d (.inr j)

theorem forms_scalar (x : Key → ℂ) : forms q x = embed q x := funext fun s => by
  cases s <;> rfl

theorem expand (x : Key → R) (s : Mark) :
    forms q x s = ∑ i : Key, embed q (Cap.pulse Key i) s • x i := by
  cases s with
  | inl k =>
    change x k = ∑ i : Key, Cap.pulse Key i k • x i
    rw [Finset.sum_eq_single_of_mem (f:=fun i => Cap.pulse Key i k • x i)
      k (Finset.mem_univ _) (fun i _ h => by simp [Cap.pulse,Ne.symm h])]
    simp [Cap.pulse]
  | inr j =>
    simp only [pulse_at]; rfl

/-- Linear relation identifying one frequency coordinate with its Fourier sum. -/
@[expose] def row (j : Key) : Mark → ℂ :=
  Sum.elim (fun i : Key => -(q^(j.val*i.val))) (fun k => if k = j then 1 else 0)

theorem row_read (j : Key) (u : Mark → R) :
    (∑ s, row q j s • u s) = u (.inr j) - forms q (readTime u) (.inr j) := by
  rw [Fintype.sum_sum_type]
  change (∑ i : Key, (-(q^(j.val*i.val))) • u (.inl i)) +
    (∑ k : Key, (if k = j then (1:ℂ) else 0) • u (.inr k)) = _
  rw [Finset.sum_eq_single_of_mem
    (f:=fun k : Key => (if k = j then (1:ℂ) else 0) • u (.inr k))
    j (Finset.mem_univ _) (fun k _ h => by rw [ite_eq_right h,zero_smul]),
    ite_eq_left rfl,one_smul]
  simp only [neg_smul,Finset.sum_neg_distrib]
  rw [add_comm,sub_eq_add_neg]; rfl

theorem row_off (j : Key) : off (V q) (row q j) := by
  intro v
  obtain ⟨p,hp⟩ := v.property
  rw [← hp]
  have h := row_read q j (embed q p)
  change (∑ s, row q j s * embed q p s) =
    embed q p (.inr j) - forms q p (.inr j) at h
  rwa [forms_scalar,sub_self] at h

end RF.T41.Fourteen.PhysicalLength.Nonresonant
