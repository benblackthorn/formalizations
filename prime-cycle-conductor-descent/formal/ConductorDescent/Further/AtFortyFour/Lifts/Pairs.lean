module

public import ConductorDescent.Further.AtFortyFour.Lifts.Sweep

/-!
# Reading the unordered pairs

Two ternary digits are determined up to order by their sum and
the square of their difference. Both quantities can be read on
the retained rows without choosing the signs of the deviations.
-/

public section

namespace ConductorDescent.FortyFour

namespace Lift

open Pack

/-- Pair sites at the same position using fibre displacement two in the cyclic case and one in
the Klein case. -/
@[expose]
def mate (k : Bool) (x : Site) : Site := (plus k x.1 (if k then 2 else 1),x.2)

/-- The two ternary pairs agree up to interchange. -/
abbrev EitherOrder (a b u v : ZMod 3) := (a = u ∧ b = v) ∨ (a = v ∧ b = u)

/-- Both digits vanish over base sites and each moving pair agrees with its fibre anchor up to
order. -/
abbrev Paired (k : Bool) (p : Case) (h : Board) :=
  ∀ x, if marks p x = 0 then h x = 0 ∧ h (mate k x) = 0 else
    EitherOrder (h x) (h (mate k x)) (h (anchor p x.1)) (h (mate k (anchor p x.1)))

private theorem recover : ∀ a b u v : ZMod 3,
    a+b = u+v → (a-b)*(a-b) = (u-v)*(u-v) → EitherOrder a b u v := by
  decide

namespace Sweep

/-- The form is supported on assigned coordinates, invariant under squaring deviations and zero
on every retained row. -/
@[expose]
def vanishes (s : Sweep) (q : Pack) : Prop :=
  s.output.inside q ∧ Grid.stable s.d q ∧ (s.output.evaluate q).occupied = 0

instance (s : Sweep) (q : Pack) : Decidable (s.vanishes q) := by
  unfold vanishes
  infer_instance

theorem gives {s : Sweep} {v : ℕ → ZMod 3} {q : Pack}
    (live : ∃ i, s.output.holds (Grid.squash s.d v) i)
    (ok : s.vanishes q) : (Reader.matrix v).val q = 0 := by
  obtain ⟨i,hi⟩ := live
  rw [← Grid.invariant ok.2.1, ← Grid.eval_read hi ok.1, read_zero, ok.2.2]
  simp

end Sweep

namespace Change

/-- The sum and squared difference of the two site forms, both represented as quadratic forms. -/
@[expose]
def shape (c : Change) (k : Bool) (x : Site) : Pack × Pack :=
  let a := c.forms x
  let b := c.forms (mate k x)
  (outer (add a b) (point 0), outer (sub a b) (sub a b))

/-- Compare the pair invariants with zero at a base site or with the corresponding anchor at a
moving site. -/
@[expose]
def residual (c : Change) (k : Bool) (p : Case) (x : Site) : Pack × Pack :=
  let q := c.shape k x
  let y := c.shape k (anchor p x.1)
  if marks p x = 0 then q else (sub q.1 y.1,sub q.2 y.2)

/-- Check the sum residual directly and the squared-difference residual after subtracting a
certified equation combination. -/
@[expose]
def checked (c : Change) (k : Bool) (p : Case) (s : Sweep) (r : Table) (x : Site) : Prop :=
  let pair := c.residual k p x
  s.vanishes pair.1 ∧
    s.vanishes (reduce (squares c k false (marks p)) pair.2 (entry r (number x)))

instance (c : Change) (k : Bool) (p : Case) (s : Sweep) (r : Table) (x : Site) :
    Decidable (c.checked k p s r x) := by
  unfold checked
  dsimp only
  infer_instance

theorem paired {c : Change} {k : Bool} {p : Case} {s : Sweep} {r : Table} {h : Board}
    (proof : ∀ i : Fin 44, c.agrees k (marks p) i.val) (eq : Rules k false (marks p) h)
    (screen : s.check (squares c k false (marks p)))
    (all : ∀ x, c.checked k p s r x) : Paired k p h := by
  let M := Reader.matrix (c.params h)
  have hz := satisfies c proof eq
  have live := Sweep.screen screen (c.param_zero h) hz
  have sum (x : Site) : M.val (c.shape k x).1 = h x + h (mate k x) := by
    simp only [M, shape, eval_outer, Reader.plus, c.reconstruct proof eq,
      Reader.basis _ (by decide : 0 < 32), param_zero, mul_one]
  have diff (x : Site) :
      M.val (c.shape k x).2 = (h x-h (mate k x))*(h x-h (mate k x)) := by
    simp only [M, shape, eval_outer, Reader.minus, c.reconstruct proof eq]
  intro x
  have a : M.val (c.residual k p x).1 = 0 := Sweep.gives live (all x).1
  have b := Sweep.gives live (all x).2
  rw [same hz] at b
  change M.val (c.residual k p x).2 = 0 at b
  unfold residual at a b
  split
  · next z =>
    simp only [ite_eq_left z, sum, diff] at a b
    have e := recover _ _ 0 0 (by simpa using a) (by simpa using b)
    exact e.elim id id
  next z =>
    simp only [ite_eq_right z, Reader.minus, sum, diff, sub_eq_zero] at a b
    exact recover _ _ _ _ a b

end Change
end Lift

end ConductorDescent.FortyFour
