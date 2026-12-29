module

public import RFT21DeletionGraphCarrier
public import RFT21CapCoordinates
public import RFT21PencilIdeal

public section

/- The space V is the range of the very labelled family entering
   signedBeta. The forward character is χ(g), not χ(−g). -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Readback
open scoped Classical

variable (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Linear map adjoining all Fourier modes to a time vector. -/
def embed : (G → ℂ) →ₗ[ℂ] (Label G → ℂ) where
  toFun p i := Cap.literal G i p
  map_add' p q := by
    funext i
    exact (Cap.literal G i).map_add p q
  map_smul' c p := by
    funext i
    exact (Cap.literal G i).map_smul c p

/-- Subspace of joint time and Fourier coordinates. -/
def space : Submodule ℂ (Label G → ℂ) := LinearMap.range (embed G)

omit [DecidableEq G] in
theorem embed_forms (p : G → ℂ) : embed G p = forms G p := by
  funext i
  cases i with
  | inl g => rfl
  | inr χ => exact Cap.sum_action G (fun g => χ g) p

omit [DecidableEq G] in
theorem member (p : G → ℂ) : forms G p ∈ space G := ⟨p,embed_forms G p⟩

omit [DecidableEq G] in
theorem picked (v : space G) : ∃ p : G → ℂ, forms G p = v.val := by
  obtain ⟨p,hp⟩ := v.property
  exact ⟨p,(embed_forms G p).symm.trans hp⟩

theorem pulse_frequency (g : G) (χ : AddChar G ℂ) :
    forms G (Cap.pulse G g) (.inr χ) = χ g := by
  change (∑ t : G, χ t * (if t = g then 1 else 0)) = χ g
  simp [mul_ite]

variable {R : Type*} [CommRing R] [Algebra ℂ R]

/-- Time part of an enlarged labelled vector. -/
@[expose] def time (x : Label G → R) : G → R := fun g => x (.inl g)

theorem expand (x : G → R) (i : Label G) :
    forms G x i = ∑ g, forms G (Cap.pulse G g) i • x g := by
  cases i with
  | inl t =>
    change x t = ∑ g, Cap.pulse G g t • x g
    rw [Finset.sum_eq_single_of_mem (f := fun g => Cap.pulse G g t • x g)
      t (Finset.mem_univ _) (fun g _ h => by simp [Cap.pulse,Ne.symm h])]
    simp [Cap.pulse]
  | inr χ =>
    simp only [pulse_frequency,Algebra.smul_def]; rfl

theorem linear (x z : G → R) :
    Deletion.LinearRows (space G) (forms G x) (against G z) := by
  constructor
  · intro c hc
    calc
      _ = ∑ i, ∑ g, (c i * forms G (Cap.pulse G g) i) • x g := by
        apply Finset.sum_congr rfl
        intro i _
        rw [expand G x i,Finset.smul_sum]
        exact Finset.sum_congr rfl fun g _ => smul_smul _ _ _
      _ = 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_eq_zero
        intro g _
        have z : (∑ i, c i * forms G (Cap.pulse G g) i) = 0 :=
          hc ⟨_,member G (Cap.pulse G g)⟩
        rw [← Finset.sum_smul,z,zero_smul]
  · intro v
    obtain ⟨p,hp⟩ := picked G v
    rw [← hp]
    simpa only [Algebra.smul_def] using annihilates G p z

end Readback
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
