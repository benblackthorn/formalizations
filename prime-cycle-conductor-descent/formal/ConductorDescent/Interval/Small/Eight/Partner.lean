module

public import ConductorDescent.Interval.Small.Eight.Placement
public import ConductorDescent.Interval.Small.Eight.Solitary

/-!
# The nonidentity element in the kernel interchanges the two triangles
-/

public section

namespace ConductorDescent.Interval.Small.EightSites

open Finset
open scoped Classical

universe u v

variable {G : Type u} [Group G] [Fintype G] {Q : Type v} [CommGroup Q] [Fintype Q]

/-- Part index after exchanging the two full triangles and fixing the punctured one. -/
@[expose]
def complement (i : Fin 8) : Fin 3 := if i.val < 2 then 0 else if i.val < 5 then 2 else 1

/-- Part index, zero on the punctured triangle and one or two on the full triangles. -/
@[expose]
def part (i : Fin 8) : Fin 3 := if i.val < 2 then 0 else if i.val < 5 then 1 else 2

theorem Spread.other {v : Fin 8 → Bool × Bool} (h : Spread v)
    (i j : Fin 8) (ne : i ≠ j) (eq : v i = v j) :
    part j = complement i := by
  obtain ⟨a,b,⟨c,d,e⟩,⟨f,g,l⟩,z⟩ := h
  have mid (i : Fin 8) (hi : i.val < 2) : v i = (false,false) := by
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> assumption
  by_cases u : i.val < 2
  · have m : j.val < 2 := lt_of_not_ge fun w => z j w (eq.symm.trans (mid i u))
    simp only [part,complement,ite_eq_left u,ite_eq_left m]
  have w : ¬j.val < 2 := fun m => z i (by omega) (eq.trans (mid j m))
  simp only [part,complement,ite_eq_right u,ite_eq_right w]
  have cases (i : Fin 8) (hi : ¬i.val < 2) :
      (i.val < 5 → i = 2 ∨ i = 3 ∨ i = 4) ∧ (¬i.val < 5 → i = 5 ∨ i = 6 ∨ i = 7) := by
    constructor <;> omega
  split_ifs with left right right
  · rcases (cases i u).1 right with rfl | rfl | rfl <;>
      rcases (cases j w).1 left with rfl | rfl | rfl <;> grind
  · rfl
  · rfl
  rcases (cases i u).2 right with rfl | rfl | rfl <;>
    rcases (cases j w).2 left with rfl | rfl | rfl <;> grind

namespace Chart

variable (C : Chart G Q) (s : Fin 8 ≃ G)

omit [Fintype Q] in
theorem shift : ∃ t : G, t ≠ 1 ∧ C.π t = 1 := by
  have two := C.two 1
  by_contra! bad
  have sub : (univ.filter fun x => C.π x = 1) ⊆ ({1} : Finset G) := by
    intro x h
    exact mem_singleton.mpr (Classical.byContradiction fun ne => bad x ne (mem_filter.mp h).2)
  have size := card_le_card sub
  rw [card_singleton] at size
  unfold population at two
  omega

omit [Fintype Q] in
theorem partner (sp : Spread (C.tag s)) {t : G} (nt : t ≠ 1) (ker : C.π t = 1)
    (i : Fin 8) : part (s.symm (s i * t)) = complement i := by
  apply sp.other
  · intro eq
    rw [Equiv.eq_symm_apply] at eq
    exact nt (mul_left_cancel (eq.symm.trans (mul_one _).symm))
  · simp only [tag,point,Equiv.apply_symm_apply,map_mul,ker,mul_one]

end Chart

end ConductorDescent.Interval.Small.EightSites
