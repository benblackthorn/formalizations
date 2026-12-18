module

public import ConductorDescent.Further.Range.Bags
public import ConductorDescent.Interval.TimePacking

/-!
# Grouping the blocks of a packing by length
-/

public section

namespace ConductorDescent.Interval

open Boundary Further.Range

variable {k p s : ℕ} {X : Multiset ℂ}

theorem split_pack {L : List ℕ} (pack : Time.Packing k X L)
    (both : ∀ q ∈ L, q = p ∨ q = s) :
    ∃ S T, X = S + T ∧ Uniform k p S ∧ Uniform k s T := by
  induction pack with
  | nil => exact ⟨0, 0, by simp, .nil, .nil⟩
  | @cons r a X L rp rd ha _ ih =>
    obtain ⟨S, T, eq, first, last⟩ := ih (fun q h => both q (List.mem_cons_of_mem _ h))
    rcases both r List.mem_cons_self with h | h
    · exact ⟨cycleBag r a + S, T, by rw [eq, add_assoc], .cons r a rp rd ha h first, last⟩
    exact ⟨S, cycleBag r a + T, by rw [eq, add_left_comm], first, .cons r a rp rd ha h last⟩

end ConductorDescent.Interval
