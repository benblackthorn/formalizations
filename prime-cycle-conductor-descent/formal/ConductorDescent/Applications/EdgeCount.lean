module

public import ConductorDescent.Applications.DifferenceCounts
public import ConductorDescent.Statements.CyclicPairs

/-!
# Site labels at a right lag

The ordered edges with endpoint labels `p` at right lag `t` are
the positions with difference `-t` in the table of the two fibres.
This applies to both numbered slots and merged label blocks.
-/

public section

namespace ConductorDescent

theorem edge_count {n : ℕ} [NeZero n] {ι : Type*} [DecidableEq ι]
    (f : CyclicTime n → ι) (t : ZMod n) (p : ι × ι) :
    differenceCount (Finset.univ.filter fun x => f (Multiplicative.ofAdd x) = p.1)
      (Finset.univ.filter fun x => f (Multiplicative.ofAdd x) = p.2) (-t) =
      (Finset.univ.filter fun x => (f x, f (x * Multiplicative.ofAdd t)) = p).card := by
  symm
  apply Finset.card_bij (fun x _ => (x.toAdd, x.toAdd + t))
  · intro x hx
    have he := (Finset.mem_filter.mp hx).2
    refine mem_differenceFibre.mpr ⟨⟨?_, ?_⟩, by simp⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Prod.fst he⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Prod.snd he⟩
  · exact fun _ _ _ _ he => Multiplicative.toAdd.injective (congrArg Prod.fst he)
  rintro ⟨x, y⟩ h
  obtain ⟨⟨hx, hy⟩, he⟩ := mem_differenceFibre.mp h
  have hxy : x + t = y := by
    rw [sub_eq_iff_eq_add, add_comm] at he
    exact eq_sub_iff_add_eq.mp (by rw [sub_eq_add_neg]; exact he)
  subst y
  refine ⟨Multiplicative.ofAdd x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
  exact Prod.ext (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2

end ConductorDescent
