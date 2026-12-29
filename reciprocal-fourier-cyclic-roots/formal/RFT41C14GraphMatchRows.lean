module

public import RFT41C14SweepDegree
public import RFT41C14ChirpRing

public section

/- The 42 generator equations, including the inverse at time zero.
   Central signs are −1 on times and +1 on frequencies. -/
noncomputable section
namespace RF.T41.Fourteen.PhysicalLength.Nonresonant.Physical
open Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
open Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint.Deletion
open RF.T41.Fourteen.PhysicalLength.Chirp
open scoped Classical

variable (q : ℂ)

variable {R S : Type*} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]

theorem frequency_read (x : Key → R) (j : Key) :
    forms q x (.inr j) = RF.T41.RootSlots.frequency q x j := by
  change (∑ i : Key, q^(j.val*i.val) • x i) = _
  simp only [Algebra.smul_def,RF.T41.RootSlots.frequency]

theorem differential_read (z : Mark → R) (i : Key) :
    differential q (scale central z) i = RF.T41.RootSlots.tangent q
      (fun k : Key => z (.inl k)) (fun j : Key => z (.inr j)) i :=
  read_signed (w:=central) q z i (fun _ => rfl) (fun _ => rfl)

theorem match_rows (x : Key → R) (z : Mark → R) :
    Weighted q central x z ↔ Isolate.Solution q x
      (fun k => z (.inl k)) (fun j => z (.inr j)) := by
  constructor
  · intro h
    refine ⟨h.anchor,fun i => h.inv (.inl i),?_,?_⟩
    · intro j
      rw [← frequency_read]
      exact h.inv (.inr j)
    · intro i hi
      rw [← differential_read q z i]
      exact h.deriv i hi
  · intro h
    refine ⟨h.anchor,?_,?_⟩
    · intro a
      cases a with
      | inl i => exact h.time i
      | inr j => rw [frequency_read]; exact h.freq j
    · intro i hi
      rw [differential_read]
      exact h.deriv i hi

theorem forms_map (f : R →ₐ[ℂ] S) (x : Key → R) (a : Mark) :
    f (forms q x a) = forms q (f ∘ x) a := by
  cases a with
  | inl i => rfl
  | inr j =>
    rw [frequency_read,frequency_read]
    simp only [RF.T41.RootSlots.frequency,map_sum,map_mul,f.commutes,Function.comp_apply]

end RF.T41.Fourteen.PhysicalLength.Nonresonant.Physical
