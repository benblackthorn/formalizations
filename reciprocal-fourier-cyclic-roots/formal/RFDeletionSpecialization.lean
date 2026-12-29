module

public import RFDeletionWeights
public import RFDeletionPulse
import RFDeletionRadial
import Mathlib.LinearAlgebra.Dual.Lemmas

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Deletion

open Module Filter Topology Escape Decone Loss

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E}

variable {d j : I}

theorem survives {u : E} {Λ : Type*} {l : Filter Λ} [l.NeBot]
    {η : Λ → I → ℂ} {z : Λ → E} (hd : rows L (Finset.univ.erase d) = ⊤)
    (hj : j ≠ d) (hu : u ≠ 0) (h : Approach L (base d j) u l η z)
    (i : I) (hi : i ≠ d) : L i u ≠ 0 :=
  no_old_escape hd (base_new hj) (breaks_old d j) hu h i hi

theorem moving_subsets (d j : I) :
    ∀ᶠ ε : ℂ in 𝓝[≠] 0, ∀ R : Finset I, R.Nonempty → R ≠ Finset.univ →
      ∑ i ∈ R, pencil (base d j) (pulse d j) ε i ≠ 0 := by
  apply eventually_all.mpr
  intro R
  by_cases h : ∑ i ∈ R, base d j i = 0
  · refine away_event.mono fun e he hn hs => ?_
    rw [pencil_sum, h, zero_add]
    apply mul_ne_zero he
    intro hz
    apply direction_breaks j R hn hs
    rw [← at_one d j, pencil_sum, h, hz, mul_zero, add_zero]
  · exact (sum_stays (base d j) (pulse d j) R h).mono fun _ he _ _ => he

omit [FiniteDimensional ℂ E] in
theorem moved_good (hd : rows L (Finset.univ.erase d) = ⊤) (hj : j ≠ d) :
    ∀ᶠ ε : ℂ in 𝓝[≠] 0, Good L (pencil (base d j) (pulse d j) ε) := by
  have htop : rows L Finset.univ = ⊤ := by
    apply top_unique
    rw [← hd]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, _, rfl⟩
    exact row_mem L _ i (Finset.mem_univ _)
  filter_upwards [moving_subsets d j] with e he
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have h : ({i} : Finset I) ≠ Finset.univ := by
      intro h
      have hi (k : I) : k = i :=
        Finset.mem_singleton.mp (h.symm ▸ Finset.mem_univ k)
      exact hj ((hi j).trans (hi d).symm)
    simpa only [Finset.sum_singleton] using he {i} (Finset.singleton_nonempty _) h
  · rw [pencil_sum, base_total, pulse_total, mul_zero, add_zero]
  · intro R hr
    have hp : R ≠ Finset.univ := by
      intro h
      have ht := hr.2.2.1
      unfold ProperRows at ht
      rw [h, htop, finrank_top, Subspace.dual_finrank_eq] at ht
      exact (lt_irrefl _) ht
    exact he R hr.1 hp hr.2.2.2.1

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Deletion
