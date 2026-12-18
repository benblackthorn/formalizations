module

public import ConductorDescent.Interval.Small.Eight.Matching

/-!
# How the split triangles occupy the four fibres
-/

public section

namespace ConductorDescent.Interval.Small.EightSites

open Finset
open scoped Classical

universe u v

variable {G : Type u} [Group G] [Fintype G] {Q : Type v} [CommGroup Q] [Fintype Q]

/-- The first pair lies over zero and each triangle meets each other fibre once. -/
@[expose]
def Spread (v : Fin 8 → Bool × Bool) : Prop :=
  v 0 = (false,false) ∧ v 1 = (false,false) ∧
  (v 2 ≠ v 3 ∧ v 2 ≠ v 4 ∧ v 3 ≠ v 4) ∧
  (v 5 ≠ v 6 ∧ v 5 ≠ v 7 ∧ v 6 ≠ v 7) ∧
  ∀ i, 2 ≤ i.val → v i ≠ (false,false)

namespace Chart

variable (C : Chart G Q) (s : Fin 8 ≃ G)

omit [Fintype Q] in
theorem off_center (w : C.tag s 1 = (false,false)) (i : Fin 8) (hi : 2 ≤ i.val) :
    C.tag s i ≠ (false,false) := by
  intro eq
  have count := C.twice s (false,false)
  rw [Fin.sum_univ_eight,C.zero,w] at count
  simp only [ite_true] at count
  fin_cases i <;> simp at hi eq
  all_goals rw [ite_eq_left eq] at count; omega

omit [Fintype Q] in
theorem place {n : ℕ} (hn : n < 718)
    (sp : spread (C.index s hn).x (C.index s hn).y = true) : Spread (C.tag s) := by
  let u (i : Fin 8) := code (C.index s hn).x (C.index s hn).y i.val
  have p (i j : Fin 8) (ne : u i ≠ u j) : C.tag s i ≠ C.tag s j := by
    intro e
    apply ne
    simp only [u,code,C.x,C.y,e]
  have sub : u 1 = 0 ∧ (u 2 ≠ u 3 ∧ u 2 ≠ u 4 ∧ u 3 ≠ u 4) ∧
      (u 5 ≠ u 6 ∧ u 5 ≠ u 7 ∧ u 6 ≠ u 7) := by
    simp only [spread,distinct,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at sp
    exact ⟨sp.1.1,⟨sp.1.2.1.1,sp.1.2.1.2,sp.1.2.2⟩,sp.2.1.1,sp.2.1.2,sp.2.2⟩
  obtain ⟨a,⟨b,c,d⟩,e,f,g⟩ := sub
  have w : C.tag s 1 = (false,false) := by
    simp only [u,code,C.x,C.y] at a
    generalize C.tag s 1 = x at a ⊢
    rcases x with ⟨v,w⟩
    cases v <;> cases w <;> first | rfl | contradiction
  exact ⟨C.zero s,w,⟨p 2 3 b,p 2 4 c,p 3 4 d⟩,⟨p 5 6 e,p 5 7 f,p 6 7 g⟩,
    C.off_center s w⟩

end Chart

end ConductorDescent.Interval.Small.EightSites
