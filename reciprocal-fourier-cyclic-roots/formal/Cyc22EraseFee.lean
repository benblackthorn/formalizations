module

public import Cyc22EraseAway

public section

/- One shore. No division by a heavy or vanishing coordinate. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving
open scoped BigOperators Classical

variable {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]

omit [Algebra ℂ R] in
theorem split_sum (A : Finset G) (f : G → R) :
    (∑ i, f i) = (∑ i ∈ A, f i) + ∑ i ∈ Aᶜ, f i := by
  have filtered (T : Finset G) : (∑ i ∈ T, f i) =
      ∑ i, if i ∈ T then f i else 0 := by
    have eqn : Finset.univ.filter (fun i : G => i ∈ T) = T :=
      Finset.ext fun i => by simp
    rw [← Finset.sum_filter,eqn]
  rw [filtered A,filtered (Aᶜ),← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ A <;> simp [Finset.mem_compl,hi]

end Cyc22.LengthInterface.Erasure.Moving
end
