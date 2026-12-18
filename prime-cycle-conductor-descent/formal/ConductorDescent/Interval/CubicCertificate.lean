module

public import ConductorDescent.Interval.CubicCombine
public import ConductorDescent.Interval.CubicTests
import ConductorDescent.Interval.CubicTransport

/-!
# A certificate for a linear consequence of the quadratic system

After substitution, verify equality of the proposed
combination and the desired form on all sums of three
generators. The difference has degree at most three,
so this identity holds everywhere.
-/

public section

namespace ConductorDescent.Interval.Cubic

universe u v

open Nine Lift

variable {n : Spot → ℕ} {p : Plan} {gs : List Form} {g : Form} {ws : List Pack}

/-- The single vector equality required of a certificate. -/
@[expose]
def Check (n : Spot → ℕ) (p : Plan) (g : Form) (ws : List Pack) : Prop :=
  signed n (p.batch tests) g = together n p ws tests

instance (n : Spot → ℕ) (p : Plan) (g : Form) (ws : List Pack) :
    Decidable (Check n p g ws) := by unfold Check; infer_instance

theorem Check.identity (h : Check n p g ws) (x : Params) :
    expression n (p.plug x) g = combine n p ws x := by
  have d := (deg_expression p n g).raise.raise.sub (deg_combine n p ws)
  apply sub_eq_zero.mp
  refine d.test (fun i => ?_) x
  have eq := congrArg (Pack.read i) h
  rw [(Pack.reader i).signed,p.batch_read tests (Pack.reader i),together_read] at eq
  exact sub_eq_zero.mpr eq

theorem Check.forces (h : Check n p g ws) (ok : p.check n gs = true)
    {v : Key → F} (valid : Valid n v) (extra : Zeros n v gs) :
    expression n v g = 0 := by
  obtain ⟨x,e⟩ := Plan.represent ok valid extra
  rw [expression_congr e,h.identity]
  exact combine_zero n p ws x (valid_of valid e)

end ConductorDescent.Interval.Cubic
