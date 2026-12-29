module

public import Order25GapPairRigidNormal

public section

/- The finite checks concern just the scalar residue ranges and the thirteen
   displayed normal triples, not a roster of input matrices. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.Rigid

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

/-- The thirteen normalized nonzero triples, grouped by which cubic coefficients vanish. -/
def decode (i : Fin 13) : Params :=
  match i.val with
  | 0 => (1,0,0)
  | 1 => (2,0,0)
  | 2 => (0,1,0)
  | 3 => (1,1,0)
  | 4 => (2,1,0)
  | 5 => (0,0,1)
  | 6 => (1,0,1)
  | 7 => (2,0,1)
  | 8 => (0,1,1)
  | 9 => (1,1,1)
  | 10 => (2,1,1)
  | 11 => (3,1,1)
  | _ => (4,1,1)

theorem canonical : ∀ i : Fin 13, canon (decode i)=decode i := by decide
theorem live : ∀ i : Fin 13, decode i ≠ (0,0,0) := by decide
theorem separate : ∀ i j : Fin 13, decode i=decode j → i=j := by decide

theorem represented {z : Params} (n : z ≠ (0,0,0)) :
    ∃ i : Fin 13, Compare (shifted z) (shifted (decode i)) := by
  suffices h : ∃ i : Fin 13, canon z = decode i by
    obtain ⟨i,e⟩ := h
    exact ⟨i,(compare_canon _ _).mpr (e.trans (canonical i).symm)⟩
  rcases z with ⟨a,b,c⟩
  by_cases hb : b=0
  · subst b
    by_cases hc : c=0
    · subst c
      have non : a ≠ 0 := fun e => n (by rw [e])
      simp only [canon,bit]
      exact (show ∀ a : F, a ≠ 0 → ∃ i : Fin 13, (residue a,0,0) = decode i
        by decide) a non
    · simp only [canon,bit,ite_eq_right hc]
      exact (show ∀ a : F, ∃ i : Fin 13, (residue a,0,1) = decode i
        by decide) a
  by_cases hc : c=0
  · simp only [canon,ite_eq_right hb,ite_eq_left hc]
    exact (show ∀ a : F, ∃ i : Fin 13, (residue a,1,0) = decode i by decide) a
  · simp only [canon,ite_eq_right hb,ite_eq_right hc]
    exact (show ∀ a : F, ∃ i : Fin 13, (a,1,1) = decode i by decide) _

theorem index_eq {i j : Fin 13}
    (h : Compare (shifted (decode i)) (shifted (decode j))) : i=j := by
  have eq := ordinary_invariant h
  rw [canonical,canonical] at eq
  exact separate i j eq

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.Rigid
end
