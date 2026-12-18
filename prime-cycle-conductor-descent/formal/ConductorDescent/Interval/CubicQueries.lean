module

public import ConductorDescent.Interval.CubicBasis

/-!
# The rows of the moment system

The six whole-fibre equations follow the forty-two
directed differences. We can append signed linear
consequences of a preceding reduction.
-/

public section

namespace ConductorDescent.Interval.Cubic

universe u v

open Nine Lift

/-- A signed sum of the original variables, true for a minus sign. -/
abbrev Form := List (Bool × Key)

/-- Equations used in the elimination, in coefficient order. -/
@[expose]
def queries : List Query :=
  ((List.finRange 3).flatMap fun r => [false,true].flatMap fun up =>
    (List.finRange 7).map fun c => Sum.inr (r,up,c)) ++
  ([false,true].flatMap fun b => (List.finRange 3).map fun x => Sum.inl (b,x))

/-- A signed linear form on active entries. -/
@[expose]
def expression (n : Spot → ℕ) (v : Key → F) (g : Form) : F :=
  (g.map fun k => if k.1 then -restrict n v k.2 else restrict n v k.2).sum

/-- Evaluate a signed linear form in all columns. -/
@[expose]
def signed (n : Spot → ℕ) (v : Key → Pack) (g : Form) : Pack :=
  (g.map fun k => if k.1 then -masked n v k.2 else masked n v k.2).sum

theorem Reader.signed {φ : Pack → F} (h : Reader φ)
    (n : Spot → ℕ) (v : Key → Pack) (g : Form) :
    φ (signed n v g) = expression n (φ ∘ v) g := by
  rw [Cubic.signed,h.sum,List.map_map,expression]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨(_|_),k⟩ _
  · exact h.masked _ _ _
  exact (h.neg _).trans (congrArg Neg.neg (h.masked _ _ _))

/-- The hypothesis contributed by the additional forms. -/
@[expose]
def Zeros (n : Spot → ℕ) (v : Key → F) (gs : List Form) : Prop :=
  ∀ g ∈ gs, expression n v g = 0

/-- Coefficients of the original variable at a slot. -/
@[expose]
def single (k : Key) : Pack := unit (code k)

/-- The linear rows before elimination. -/
@[expose]
def linearRows (n : Spot → ℕ) (gs : List Form) : List Pack :=
  queries.map (columns n single false) ++ gs.map (signed n single)

theorem linear_zero {n : Spot → ℕ} {v : Key → F} (h : Valid n v) {gs : List Form}
    (hz : Zeros n v gs) : ∀ p ∈ linearRows n gs, eval v p = 0 := by
  have e : eval v ∘ single = v := funext (eval_unit v)
  intro p hp
  rcases List.mem_append.mp hp with m | m
  · obtain ⟨q,_,rfl⟩ := List.mem_map.mp m
    rw [(eval_reader v).columns (by simp) n single q,e]
    exact h _ _
  obtain ⟨g,mem,rfl⟩ := List.mem_map.mp m
  rw [(eval_reader v).signed,e]
  exact hz g mem

end ConductorDescent.Interval.Cubic
