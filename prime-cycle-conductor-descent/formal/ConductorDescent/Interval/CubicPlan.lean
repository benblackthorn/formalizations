module

public import ConductorDescent.Interval.CubicQueries
public import ConductorDescent.Interval.CubicMix

/-!
# Checking a parametrization by linear combinations

For each active slot store a form in the free parameters
and a combination of the equations. Their sum must be
the original coordinate vector. This check needs no
assumption about rank or independence of the parameters.
-/

public section

namespace ConductorDescent.Interval.Cubic

universe u v

open Nine Lift

/-- Free coordinates and two masks for every output slot. -/
structure Plan where
  /-- Original slot numbers to use as parameters. -/
  free : List ℕ
  /-- Parameter coefficients and equation coefficients in slot order. -/
  rows : List (Pack × Pack)

namespace Plan

/-- The free coordinate vectors. -/
@[expose]
def base (p : Plan) (i : Fin 22) : Pack := unit (p.free[i.val]?.getD 0)

/-- Coefficients in the free coordinates. -/
@[expose]
def coeff (p : Plan) (k : Key) := (p.rows[code k]?.getD (0,0)).1

/-- Coefficients multiplying the original equations. -/
@[expose]
def witness (p : Plan) (k : Key) := (p.rows[code k]?.getD (0,0)).2

/-- The parametrization evaluated on a single input. -/
@[expose]
def plug (p : Plan) (x : Params) (k : Key) : F := linear (p.coeff k) x

/-- Evaluate the parametrization on all columns. -/
@[expose]
def batch (p : Plan) (x : Fin 22 → Pack) (k : Key) : Pack := parallel (p.coeff k) x

/-- The linear identities to test. -/
@[expose]
def check (p : Plan) (n : Spot → ℕ) (gs : List Form) : Bool :=
  let rows := linearRows n gs
  slots.all fun k => !active n k || decide
    (single k = p.batch p.base k + blend (p.witness k) 0 rows)

theorem batch_read (p : Plan) (x : Fin 22 → Pack) {φ : Pack → F} (h : Reader φ) :
    φ ∘ p.batch x = p.plug (φ ∘ x) := funext fun k => h.parallel (p.coeff k) x

theorem represent {p : Plan} {n : Spot → ℕ} {gs : List Form} (ok : p.check n gs = true)
    {v : Key → F} (h : Valid n v) (hz : Zeros n v gs) :
    ∃ x, restrict n v = restrict n (p.plug x) := by
  let φ := eval v
  have a : Reader φ := eval_reader v
  refine ⟨φ ∘ p.base,funext fun k => ?_⟩
  unfold restrict
  split
  next e =>
    have eq := List.all_eq_true.mp ok k (mem_slots k)
    simp only [e,Bool.not_true,Bool.false_or,decide_eq_true_eq] at eq
    have zero : ∀ x ∈ (linearRows n gs).map φ, x = 0 := by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      exact linear_zero h hz y hy
    have core := congrArg φ eq
    rw [a.add,a.blend,mix_zero _ _ _ zero,add_zero] at core
    have first : φ (single k) = v k := eval_unit v k
    exact first.symm.trans (core.trans (a.parallel _ _))
  rfl

end Plan
end ConductorDescent.Interval.Cubic
