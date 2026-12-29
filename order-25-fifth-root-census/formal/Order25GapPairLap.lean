module

public import Order25GapPairAction
import Mathlib.Algebra.Field.ZMod

public section

/- At k=4 the outgoing difference changes, not the stored index.
   A single five-leg excursion need not have zero total cost. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Gauge

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

/-- The rectangle cost of step n on the line starting at (a,4) with increment (d,h). -/
def leg (a d h n : F) : F :=
  cost (a+n*d,4+n*h) (a+n*d+d,4+n*h+h)

/-- The new row increment after reflection about the exceptional image of a. -/
@[expose]
def spin (a d : F) : F :=
  port 4 (2*port 4 a-port 4 (a-d))-a

/-- The initial potential 3(a−1)d² on the exceptional fibre. -/
def seed (a d : F) : F := 3*(a-1)*d^2

/-- Sum the first n terms in residue order from zero through four. -/
@[expose]
def partialCost (f : F → F) (n : F) : F :=
  if n=0 then 0 else if n=1 then f 0 else if n=2 then f 0 + f 1
  else if n=3 then f 0 + f 1 + f 2 else f 0 + f 1 + f 2 + f 3

theorem advance (f : F → F) (n : F) (hn : n+1 ≠ 0) :
    partialCost f (n+1) - partialCost f n = f n := by
  rcases (show ∀ i : F, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by decide) n with
    e|e|e|e|e
  · subst n
    change f 0 - 0 = f 0
    ring
  · subst n
    change f 0 + f 1 - f 0 = f 1
    ring
  · subst n
    change f 0 + f 1 + f 2 - (f 0 + f 1) = f 2
    ring
  · subst n
    change f 0 + f 1 + f 2 + f 3 - (f 0 + f 1 + f 2) = f 3
    ring
  · subst n
    exact (hn (by decide)).elim

/-- The total rectangle cost on the five steps from one visit to fibre 4 to the next. -/
def tally (a d h : F) : F :=
  partialCost (leg a d h) 4 + leg a d h 4

/-- Each cut is just 5 choices of a times 5 choices of d,
    read from the original two exceptional offset columns. -/
private theorem tallyOne : ∀ a d : F, tally a d 1 = (1-a)*d^2 := by decide
private theorem tallyTwo : ∀ a d : F, tally a d 2 = (1-a)*d^2 := by decide
private theorem tallyThree : ∀ a d : F, tally a d 3 = (1-a)*d^2 := by decide
private theorem tallyFour : ∀ a d : F, tally a d 4 = (1-a)*d^2 := by decide

theorem lap (a d h : F) (hh : h ≠ 0) : tally a d h = (1-a)*d^2 := by
  rcases (show ∀ i : F, i ≠ 0 → i=1 ∨ i=2 ∨ i=3 ∨ i=4 by decide) h hh with
    e|e|e|e
  · rw [e]; exact tallyOne a d
  · rw [e]; exact tallyTwo a d
  · rw [e]; exact tallyThree a d
  · rw [e]; exact tallyFour a d

theorem spin_law : ∀ a d : F,
    spin a (spin a d) = d ∧ (spin a d = d ↔ a=1 ∨ d=0) ∧
      seed a (spin a d) - seed a d = (1-a)*d^2 := by decide

/-- Transport the initial potential along the line to the specified block. -/
def gauge (s k h d : F) : F :=
  let n := (k-4)/h
  let a := s-n*d
  seed a d + partialCost (leg a d h) n

theorem atFour (a d h : F) : gauge a 4 h d = seed a d := by
  simp [gauge,partialCost]

theorem return_step (a d h : F) (hh : h ≠ 0) :
    gauge a 4 h (spin a d) - gauge (a-d) (4-h) h d =
    cost (a-d,4-h) (a,4) := by
  have back : (4-h-4)/h=4 := by
    apply (div_eq_iff hh).mpr
    rw [show (4:F) = -1 by decide]
    ring
  have finish : leg a d h 4 = cost (a-d,4-h) (a,4) := by
    unfold leg
    rw [show a+4*d=a-d by rw [show (4:F) = -1 by decide]; ring,
      show 4+4*h=4-h by rw [show (4:F) = -1 by decide]; ring,
      sub_add_cancel,sub_add_cancel]
  have close := (spin_law a d).2.2.trans (lap a d h hh).symm
  unfold tally at close
  rw [finish] at close
  rw [atFour]
  simp only [gauge,back,show a-d-4*d=a by rw [show (4:F) = -1 by decide]; ring]
  calc
    _ = (seed a (spin a d)-seed a d) - partialCost (leg a d h) 4 := by ring
    _ = _ := by rw [close]; ring

theorem plain_step (s k h d : F) (hh : h ≠ 0) (hk : k+h ≠ 4) :
    gauge (s+d) (k+h) h d - gauge s k h d = cost (s,k) (s+d,k+h) := by
  let n := (k-4)/h
  let a := s-n*d
  have start : n*h=k-4 := div_mul_cancel₀ _ hh
  have forward : (k+h-4)/h=n+1 := by
    apply (div_eq_iff hh).mpr
    rw [add_mul,start]
    ring
  have nz : n+1 ≠ 0 := by
    rw [← forward]
    exact div_ne_zero (sub_ne_zero.mpr hk) hh
  have same : s+d-(n+1)*d = a := by unfold a; ring
  have path : leg a d h n = cost (s,k) (s+d,k+h) := by
    unfold leg
    rw [show a+n*d=s by unfold a; ring,start,show 4+(k-4)=k by ring]
  change gauge (s+d) (k+h) h d - (seed a d + partialCost (leg a d h) n) = _
  simp only [gauge,forward,same]
  calc
    _ = partialCost (leg a d h) (n+1) - partialCost (leg a d h) n := by ring
    _ = _ := (advance _ _ nz).trans path

end LegendrePairs.Order25.FifthCensus.GapPair.Gauge
end
