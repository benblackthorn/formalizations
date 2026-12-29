module

public import RFEscapeInterior
import Mathlib.LinearAlgebra.Dual.Lemmas

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Deletion

open Module Filter Escape

variable {I E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E} {w : I → ℂ}

variable {u : E} {Λ : Type*} {l : Filter Λ} {η : Λ → I → ℂ} {z : Λ → E}

omit [FiniteDimensional ℂ E] in
/-- Evaluate the full critical equation on the radial displacement.
An incident added hyperplane is allowed to have limiting weight zero. -/
theorem radial [l.NeBot] {R : Finset I} (hr : Incident L u R)
    (h : Approach L w u l η z) : ∑ i ∈ R, w i = 0 :=
  balance L hr (fun _ hi => hi)
    ⟨LinearMap.id, fun _ _ => rfl, fun _ hi hni => (hni hi).elim⟩ h

theorem not_all_old {d : I} (hd : rows L (Finset.univ.erase d) = ⊤)
    (hu : u ≠ 0) {R : Finset I} (hr : Incident L u R) :
    R.erase d ≠ Finset.univ.erase d := by
  intro he
  have hp := proper L hu hr (Finset.erase_subset d R)
  unfold ProperRows at hp
  rw [he, hd, finrank_top, Subspace.dual_finrank_eq] at hp
  exact (lt_irrefl _) hp

omit [Fintype I] in
theorem erase_zero {d : I} (hw : w d = 0) {R : Finset I} (hb : ∑ i ∈ R, w i = 0) :
    ∑ i ∈ R.erase d, w i = 0 := by
  by_cases h : d ∈ R
  · have ht := Finset.sum_erase_add R w h
    rw [hw, add_zero, hb] at ht
    exact ht
  · rw [Finset.erase_eq_of_notMem h, hb]

/-- All old poles, including the old gauge, survive every nonzero
projective limit. No condition is imposed on the marked row there. -/
theorem no_old_escape [l.NeBot] {d : I} (hd : rows L (Finset.univ.erase d) = ⊤)
    (hw : w d = 0)
    (hs : ∀ J : Finset I, J.Nonempty → d ∉ J → J ≠ Finset.univ.erase d →
      ∑ i ∈ J, w i ≠ 0)
    (hu : u ≠ 0) (h : Approach L w u l η z) (i : I) (hi : i ≠ d) :
    L i u ≠ 0 := by
  intro hz
  obtain ⟨R, hr⟩ := incident_exists L u
  have hn : (R.erase d).Nonempty := ⟨i, Finset.mem_erase.mpr ⟨hi, (hr i).mp hz⟩⟩
  exact hs _ hn (Finset.notMem_erase d R) (not_all_old hd hu hr)
    (erase_zero hw (radial hr h))

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Deletion
