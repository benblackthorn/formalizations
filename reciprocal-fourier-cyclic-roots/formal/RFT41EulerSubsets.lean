module

public import RFT41EulerMove
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil

open Module Decone Loss Compactness Fibre Escape Deletion Euler

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E}
  (d : I)

theorem sum_carried (f : Finset I → ℤ) :
    (∑ J : Finset (Old d), f (carry d J)) =
      ∑ R ∈ (Finset.univ.erase d).powerset, f R := by
  refine Finset.sum_bij (fun J _ => carry d J) (fun J _ =>
    Finset.mem_powerset.mpr (carry_sub d J)) ?_ ?_ (fun _ _ => rfl)
  · intro J _ K _ h
    exact Finset.map_injective (Function.Embedding.subtype (fun i : I => i ≠ d)) h
  · intro R hR
    obtain ⟨J, rfl⟩ := carry_cover d R (Finset.mem_powerset.mp hR)
    exact ⟨J, Finset.mem_univ _, rfl⟩

theorem sum_by_label (f : Finset I → ℤ) :
    (∑ R : Finset I, f R) = (∑ J : Finset (Old d), f (carry d J)) +
      ∑ J : Finset (Old d), f (insert d (carry d J)) := by
  rw [sum_carried d f, sum_carried d (fun R => f (insert d R))]
  have h := Finset.sum_powerset_insert (Finset.notMem_erase d Finset.univ) f
  rw [Finset.insert_erase (Finset.mem_univ d), Finset.powerset_univ] at h
  exact h

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil
