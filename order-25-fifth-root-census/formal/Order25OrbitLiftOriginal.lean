module

public import Order25OrbitLiftForms
import Order25OrbitLiftNormal

public section

/- Each transpose-stable class in the translation subclass contains a symmetric representative
under ordinary equivalence. -/
namespace LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale.Affine
namespace Symmetric
open TransposeJoin Affine.Positive

theorem lift_iff (q : OriginalClasses) :
    Eligible q ↔ ∃ b, Represents q b := by
  constructor
  · intro h
    obtain ⟨⟨x,e⟩,t⟩ := (union_iff fifth q).mp ((eligible_iff q).mp h)
    rw [← e] at t ⊢
    have sameGrid := (stable_at x).mp t
    rw [turn_cl] at sameGrid
    exact reduce_crossed x sameGrid
  · rintro ⟨b,e,g,r,_,s,_⟩
    exact ⟨array b,e,g,Or.inl r,by rw [s]; exact stay _⟩

theorem concrete (A : Table) (g : Butson A) (u : HasTranslation A ∨ HasColumn A)
    (fixed : Ordinary (T A) A) :
    ∃ B : Table, Ordinary A B ∧ Butson B ∧ HasTranslation B ∧ HasColumn B ∧
      T B=B ∧ ∀ i j : Site, value B i j=value B j i := by
  obtain ⟨b,e,p,r,c,s,t⟩ := (lift_iff (tag A)).mp ⟨A,rfl,g,u,fixed⟩
  exact ⟨array b,(tag_eq _ _).mp e.symm,p,r,c,s,t⟩

/-- A selector-free statement. This does not require a table listing
    witnesses for all fixed classes or even the size of that set. -/
theorem original_symmetric (q : Positions) :
    ∃ B : Table, tag B=q.val ∧ Butson B ∧ T B=B ∧
      ∀ i j : Site, value B i j=value B j i := by
  obtain ⟨b,e,p,_,_,s,t⟩ := (lift_iff q.val).mp q.property
  exact ⟨array b,e,p,s,t⟩

end Symmetric
end LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale.Affine
