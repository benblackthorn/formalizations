module

public import ConductorDescent.Interval.PrismAffine
public import ConductorDescent.Interval.PrismMarks

/-!
# The reindexing preserves the full conditions

Even on a nonabelian time group, a negative sign on the
second row just interchanges the two letters in its difference.
Both their grades lie in the two-element domain of the change.
-/

public section

namespace ConductorDescent.Interval.Prism

universe u v

open Finset Digits

variable {d : Fin 7} {G : Type u} [Fintype G] {a b : G → Fin 49} {ε : Bool}

private theorem copy {I : Type u} [Fintype I] {x y : I → Fin 49} {m : Fin 7 → ℕ}
    (h : Uniform x m) (ne : d ≠ 0) (s : Fin 7) (e : ∀ i, y i = relabel d s (x i)) :
    Uniform y m := by
  intro j
  obtain ⟨c,rfl⟩ := (Finite.surjective_of_injective (relabel_inj ne s)) j
  have g : grade (relabel d s c) = grade c := grade_join _ _
  rw [g,← h c]
  simp only [count,e,(relabel_inj ne s).eq_iff]

private theorem supported {a : G → Fin 49}
    (h : Uniform (adjoin a) (counts (0,1,1) 1)) (x : G) :
    grade (a x) = 0 ∨ grade (a x) = 1 :=
  (by decide : ∀ i, 0 < counts (0,1,1) 1 i → i = 0 ∨ i = 1) _ (h.used x)

omit [Fintype G] in
private theorem marked (a : G → Fin 49) (d s : Fin 7) (i : Option G) :
    adjoin (relabel d s ∘ a) i = relabel d s (adjoin a i) := by
  cases i
  · exact (relabel_zero d s).symm
  rfl

private theorem negated (h : Uniform (adjoin b) (counts (0,1,1) 1)) (d s : Fin 7)
    (ε : Bool) (i : Option G) :
    adjoin (signed ε (relabel d s ∘ b)) i = relabel d s (adjoin (signed ε b) i) := by
  cases i
  · exact (relabel_zero d s).symm
  next x =>
    cases ε
    · rfl
    have t := relabel_sub d s 0 (b x) (.inl rfl) (supported h x)
    rw [zero_sub,relabel_zero,zero_sub] at t
    exact t.symm

variable [Group G]

theorem replace (h : Oriented a b equal ε) (ne : d ≠ 0) (s : Fin 7) :
    Oriented (relabel d s ∘ a) (relabel d s ∘ b) equal ε := by
  have l := copy h.left ne s (marked a d s)
  have r := copy h.right ne s (marked b d s)
  obtain ⟨m,w⟩ := h.original.2.1
  refine ⟨l,r,⟨_,l⟩,⟨m,copy w ne s (negated h.right d s ε)⟩,fun t nt => ?_⟩
  obtain ⟨z,e⟩ := h.original.2.2 t nt
  refine ⟨z,copy e ne s ?_⟩
  rintro ((_ | x) | (_ | x))
  · exact (relabel_zero d s).symm
  · exact (relabel_sub d s _ _ (supported h.left x) (supported h.left (x*t))).symm
  · exact (relabel_zero d s).symm
  change signed ε (relabel d s ∘ b) x - signed ε (relabel d s ∘ b) (x*t) =
    relabel d s (signed ε b x - signed ε b (x*t))
  cases ε
  · exact (relabel_sub d s _ _ (supported h.right x) (supported h.right (x*t))).symm
  simp only [signed,ite_true,Function.comp_apply,neg_sub_neg]
  exact (relabel_sub d s _ _ (supported h.right (x*t)) (supported h.right x)).symm

end ConductorDescent.Interval.Prism
