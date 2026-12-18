module

public import ConductorDescent.Interval.LiftSingle
public import ConductorDescent.Interval.NineColumnsMod

/-!
# Refinement of a three-time table

Each high time has three letters. A refinement
retains the divisibility of the projected columns
and an exact sum along each low time fibre.
-/

public section

namespace ConductorDescent.Interval.Lift

universe u v

open Finset Digits

variable {H : Type v} [CommGroup H] [Fintype H] {σ : H →* Nine.Three}

/-- The two tables on nine times and the constraints used in the lift. -/
structure Refinement (C : Nine.Chart σ) (n : Spot → ℕ) where
  /-- Letter populations in the two rows. -/
  A : Bool → H → Fin 49 → ℕ
  /-- Grade populations in the two rows. -/
  D : Bool → H → Fin 7 → ℕ
  rows : ∀ b, Nine.Binary (A b) (D b)
  total : ∀ s : Spot, (∑ u, A s.side (C.cell (s.time,u))
    (join (level s.upper) s.colour)) = n s
  divides : Nine.Divisible (A false) (A true)

variable {C : Nine.Chart σ} {n : Spot → ℕ}

omit [CommGroup H] in
theorem binary_size {A : H → Fin 49 → ℕ} {D : H → Fin 7 → ℕ}
    (a : Nine.Binary A D) (y : H) :
    (∑ p, ∑ c, A y (join (level p) c)) = 3 := by
  rw [Fintype.sum_bool,add_comm]
  exact (congrArg₂ (· + ·) (a.fold y 0).symm (a.fold y 1).symm).trans (a.size y)

/-- Read the high digit populations in the selected coordinates. -/
@[expose]
def Refinement.split (a : Refinement C n) : Split n where
  carry := C.carry
  cells s u := a.A s.side (C.cell (s.time,u)) (join (level s.upper) s.colour)
  low := a.total
  size b x u := binary_size (a.rows b) (C.cell (x,u))

variable {G : Type u} [Group G] [Fintype G] {π : G →* H}

private theorem compose (C : Nine.Chart σ) (π : G →* H) (a : G → Fin 49)
    (x : Fin 3) (j : Fin 49) :
    (∑ u, table π a (C.cell (x,u)) j) = table (σ.comp π) a (.ofAdd x) j := by
  classical
  have eq := sum_card_fiberwise_eq_card_filter (sites a j)
    (univ.filter fun y => σ y = .ofAdd x) π
  simp only [mem_filter,mem_univ,true_and] at eq
  rw [sum_filter,← Equiv.sum_comp C.cell,Fintype.sum_prod_type] at eq
  have tag (y : Fin 3) (u : Nine.F) : (σ (C.cell (y,u)) = .ofAdd x) ↔ y = x := by
    rw [C.tag]
    rfl
  simp only [tag] at eq
  rw [sum_comm] at eq
  simp only [sum_ite_eq',mem_univ,↓reduceIte] at eq
  simpa only [table,population,MonoidHom.comp_apply] using! eq

private theorem low (C : Nine.Chart σ) (π : G →* H) (a : G → Fin 49)
    {r : Prism.Row} (h : Prism.Fits (table (σ.comp π) a) r)
    (x : Fin 3) (p : Bool) (c : Fin 7) :
    (∑ u, table π a (C.cell (x,u)) (join (level p) c)) =
      Prism.pop (if p then r.2 else r.1) x c := by
  rw [compose]
  cases p
  · exact (h x c).1
  exact (h x c).2

theorem refine {a b : G → Fin 49} {ε : Bool} {t : Prism.Table}
    (C : Nine.Chart σ) (h : Oriented a b Prism.equal ε) (n : Fintype.card G = 27)
    (nine : Fintype.card H = 9) (onto : Function.Surjective π)
    (l : Prism.Fits (table (σ.comp π) a) t.1)
    (r : Prism.Fits (table (σ.comp (view π ε)) b) t.2) :
    Nonempty (Refinement C (count t)) := by
  obtain ⟨u,v,d⟩ := Nine.conditions h n nine onto
  refine ⟨fun i => if i then table (view π ε) b else table π a,
    fun i => if i then table (view π ε) (grade ∘ b) else table π (grade ∘ a),?_,?_,d⟩
  · rintro (_|_)
    · exact u
    exact v
  rintro ⟨(_|_),x,p,c⟩
  · exact low C π a l x p c
  exact low C (view π ε) b r x p c

end ConductorDescent.Interval.Lift
