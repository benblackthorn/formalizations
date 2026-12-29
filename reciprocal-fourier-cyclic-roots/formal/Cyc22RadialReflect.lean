module

public import Cyc22RadialDual

public section

open scoped BigOperators

/- Bᶜ is −V. The map i↦−i below is on actual ZMod 22 labels. -/
namespace Cyc22.LengthInterface.Boundary.Flux

theorem reflect_off (V : Finset G) (i : G) :
    -i ∈ (freqZeros V)ᶜ ↔ i ∈ V := by
  simp only [freqZeros,Finset.mem_compl,Finset.mem_filter,Finset.mem_univ,true_and,
    neg_neg,not_not]

theorem reflect_sum (V : Finset G) (f : Vec) :
    (∑ j ∈ (freqZeros V)ᶜ, f j) = ∑ i ∈ V, f (-i) := by
  symm
  refine Finset.sum_bij (fun i _ => -i) ?_ ?_ ?_ ?_
  · exact fun i hi => (reflect_off V i).mpr hi
  · intro i _ j _ e
    simpa using e
  · intro j hj
    have mem : -j ∈ V := (reflect_off V (-j)).mp (by simpa using hj)
    exact ⟨-j,mem,neg_neg j⟩
  exact fun _ _ => rfl

variable {q : ℂ} {A V : Finset G} {h w a b : Vec}

end Cyc22.LengthInterface.Boundary.Flux
