module

public import ConductorDescent.Interval.Upper.TripleSlots
import Mathlib.Tactic.FinCases

/-!
# Realizing all three blocks on the original sites
-/

public section

namespace ConductorDescent.Interval.Upper

open Boundary Further.Range

universe u

variable {k p r q h j : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
  {X Y : Multiset ℂ}

open Finset
open scoped Classical

variable {z : ℂ}
  {w : Triple k A} {v : Triple k B}

omit [Fintype G] in
private theorem split (S : Finset G) (eq : S.val.map A = X + Y) :
    ∃ T ⊆ S, T.val.map A = X ∧ (S \ T).val.map A = Y := by
  obtain ⟨T, sub, same⟩ := realize_part (S := S) A
    (show X ≤ S.val.map A by rw [eq]; exact le_self_add)
  have whole : T.disjUnion (S \ T) sdiff_disjoint.symm = S := by
    ext x
    simp only [mem_disjUnion, mem_sdiff]
    exact ⟨fun h => h.elim (@sub x) And.left, fun h => or_iff_not_imp_left.mpr fun a => ⟨h, a⟩⟩
  have sum : S.val.map A = X + (S \ T).val.map A := by
    conv_lhs => rw [← whole, disjUnion_val, Multiset.map_add, same]
  exact ⟨T, sub, same, add_left_cancel (sum.symm.trans eq)⟩

theorem locate (w : Triple k A) : Nonempty (Located w) := by
  obtain ⟨S, _, a, cut⟩ := split univ w.partition
  obtain ⟨T, ts, c, tail⟩ := split _ cut
  obtain ⟨U, us, d, rest⟩ := split _ tail
  let R := ((univ \ S) \ T) \ U
  have st : Disjoint S T := sdiff_disjoint.symm.mono_right ts
  have su : Disjoint S U := sdiff_disjoint.symm.mono_right (us.trans sdiff_subset)
  have tu : Disjoint T U := sdiff_disjoint.symm.mono_right us
  refine ⟨![S, T, U], R, ?_, rest, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact a
    · exact c
    exact d
  · intro x
    by_cases hs : x ∈ S
    · exact .inr ⟨0, hs⟩
    by_cases ht : x ∈ T
    · exact .inr ⟨1, ht⟩
    by_cases hu : x ∈ U
    · exact .inr ⟨2, hu⟩
    exact .inl (by simp [R, hs, ht, hu])
  · intro i j ne
    fin_cases i <;> fin_cases j <;> first
      | exact (ne rfl).elim
      | exact st
      | exact st.symm
      | exact su
      | exact su.symm
      | exact tu
      | exact tu.symm
  intro i
  fin_cases i
  · exact sdiff_disjoint.symm.mono_right (sdiff_subset.trans sdiff_subset)
  · exact sdiff_disjoint.symm.mono_right sdiff_subset
  exact sdiff_disjoint.symm

end ConductorDescent.Interval.Upper
