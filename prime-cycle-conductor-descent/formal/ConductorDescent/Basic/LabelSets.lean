module

public import ConductorDescent.Statements.Pairs

/-!
# Ratios and positions in short lists of labels
-/

public section

namespace ConductorDescent

open Finset

open scoped Classical

/-- Ratios of distinct labels. -/
@[expose]
noncomputable def ratios (s : Finset ℂ) : Finset ℂ :=
  s.offDiag.image (fun t => t.1 / t.2)

/-- Ordered pairs of distinct sites with equal labels. -/
@[expose]
noncomputable def contacts (L : Fin 4 → ℂ) : Finset (Fin 4 × Fin 4) :=
  univ.offDiag.filter fun e => L e.1 = L e.2

/-- Coset representatives `1, a, b, c`, with `c` at every index from three on. -/
@[expose]
noncomputable def reps (a b c : ℂ) (i : ℕ) : ℂ :=
  if i = 0 then 1 else if i = 1 then a else if i = 2 then b else c

/-- Six ordered edges among the three blocks. -/
@[expose]
def tripleEdges := (univ : Finset (Fin 3)).offDiag

theorem mem_tripleEdges {i j : Fin 3} (ne : i ≠ j) : (i, j) ∈ tripleEdges :=
  mem_offDiag.mpr ⟨mem_univ _, mem_univ _, ne⟩

/-- Choice of time direction. -/
@[expose]
def signedIndex (e : Bool) (y : Fin 3) : Fin 3 := if e then -y else y

end ConductorDescent
