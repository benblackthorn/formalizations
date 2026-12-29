module

public import Order25FourIncidence
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Combine fixed counts for row permutation types and affine fibre types to compute the orbit
average. -/

public section

namespace LegendrePairs.Order25.FourByFour

/-- All 120 row actors are represented. The last 50 have no fixed
    direction profile. This is different from a zero-dimensional quotient. -/
inductive Row where
  | id | twoTwo | four | five | excluded
  deriving DecidableEq

/-- The fibre types are identity, slope −1, order four and nonzero translation. -/
inductive Slot where
  | id | neg | fourth | translation
  deriving DecidableEq

/-- The numbers of row permutations of the five types, including the 50 excluded permutations. -/
@[expose]
def rows : Row → ℕ
  | .id => 1
  | .twoTwo => 15
  | .four => 30
  | .five => 24
  | .excluded => 50

/-- Multiplicities of the four types among the twenty affine fibre permutations. -/
@[expose]
def slots : Slot → ℕ
  | .id => 1
  | .neg => 5
  | .fourth => 10
  | .translation => 4

/-- Number of fixed independent offsets, summed over the fixed ordered
    profiles for a single actor. The exponents refer to fixed dimensions. -/
@[expose]
def grid (X : ℕ) : Row → Slot → ℕ
  | .id,      .id          => 6*X^9 + 150*X^8 + 7620*X^7
  | .id,      .neg         => 6*X^6 + 210*X^5
  | .id,      .fourth      => 6*X^3 + 30*X^2
  | .id,      .translation => 6*X^3
  | .twoTwo,  .id          => 32*X^6
  | .twoTwo,  .neg         => 4*X^5 + 68*X^4
  | .twoTwo,  .fourth      => 12*X^3
  | .twoTwo,  .translation => 2*X^2
  | .four,    .id          => 32*X^3
  | .four,    .neg         => 8*X^3
  | .four,    .fourth      => 2*X^3 + 10*X^2
  | .four,    .translation => 2*X
  | .five,    .id          => X^3
  | .five,    .neg         => X^2
  | .five,    .fourth      => X
  | .five,    .translation => X^3 + 5*X^2
  | .excluded, _           => 0

/-- Sum the four entries in a fixed row of the table of permutation types. -/
def across (f : Row → Slot → ℕ) (r : Row) : ℕ :=
  f r .id + f r .neg + f r .fourth + f r .translation

/-- Sum the entries over all row and fibre types before weighting. -/
def collect (f : Row → Slot → ℕ) : ℕ :=
  across f .id + across f .twoTwo + across f .four +
    across f .five + across f .excluded

/-- Multiply each table entry by the two permutation multiplicities. -/
def weigh (f : Row → Slot → ℕ) (i : Row) (j : Slot) : ℕ :=
  rows i * slots j * f i j

/-- Sum with multiplicity over the 120 row permutations and twenty affine fibre maps. -/
def total (f : Row → Slot → ℕ) : ℕ := collect (weigh f)

theorem bands :
    across (weigh (grid 5)) .id = 669393000 ∧
    across (weigh (grid 5)) .twoTwo = 11853000 ∧
    across (weigh (grid 5)) .four = 421200 ∧
    across (weigh (grid 5)) .five = 31200 ∧
    across (weigh (grid 5)) .excluded = 0 := by decide

theorem mass : total (grid 5) = 681698400 := by decide
theorem actors : total (fun _ _ => 1) = 2400 := by decide

/-- Separately evaluated overlap expressions. The zero mixed table is
    included once in each. These are numerical identities only. -/
def overlap (x : ℕ) : ℕ :=
  (x^9+10*x^6+25*x^5+194*x^3+90*x^2+80*x)/400

/-- The twisted fixed-point average for the twenty affine substitutions, evaluated at x. -/
def transposeFixed (x : ℕ) : ℕ :=
  (x^6+5*x^3+4*x^2+10*x)/20

/-- The Burnside average for the ordinary row-translation classes over all 2400 substitutions. -/
def arm : ℕ := total (grid 5) / total (fun _ _ => 1)

theorem closed : arm = 284041 ∧ overlap 5 = 5536 ∧ transposeFixed 5 = 820 := by
  decide

/-- Arithmetic transfer only, once the same-domain identifications and
    column-by-transpose comparison have been made separately. -/
theorem seven (r c b f : ℕ) (hr : r = arm) (hc : c = r)
    (hb : b = overlap 5) (hf : f = transposeFixed 5) :
    r-b = 278505 ∧ r = 284041 ∧ c = 284041 ∧ b = 5536 ∧
    r+c-b = 562546 ∧ f = 820 ∧ (r+c-b+f)/2 = 281683 := by
  rw [hc, hr, hb, hf]
  decide

theorem guards :
    (∀ t, grid 5 .excluded t ≠ 5^0) ∧
    grid 5 .five .translation ≠ 6*5^3 ∧
    weigh (grid 5) .five .translation = 24000 := by
  refine ⟨?_, ?_⟩
  · intro t
    cases t <;> decide
  · decide

variable {A X Q : Type} [Fintype A]

/-- The indicator of the specified pair of row and fibre types. -/
@[expose]
def hit (i : Row) (j : Slot) (r : Row) (t : Slot) : ℕ :=
  if i=r ∧ j=t then 1 else 0

private theorem one_slot (i : Row) (j : Slot) (f : Row → Slot → ℕ) :
    collect (fun r t => hit i j r t * f r t) = f i j := by
  cases i <;> cases j <;> simp [collect,across,hit]

/-- Multiplicities are an exact requirement for the actual type maps. -/
@[expose]
def Typed (row : A → Row) (slot : A → Slot) : Prop :=
  ∀ r t, (∑ a, hit (row a) (slot a) r t) = rows r * slots t

theorem aggregate (row : A → Row) (slot : A → Slot) (ht : Typed row slot)
    (f : Row → Slot → ℕ) : (∑ a, f (row a) (slot a)) = total f := by
  let v (a : A) (r : Row) (t : Slot) := hit (row a) (slot a) r t * f r t
  have h (r : Row) (t : Slot) : (∑ a, v a r t) = weigh f r t := by
    unfold v weigh
    rw [← Finset.sum_mul, ht r t]
  calc
    _ = ∑ a, collect (v a) := by
      exact Finset.sum_congr rfl fun a _ => (one_slot (row a) (slot a) f).symm
    _ = collect (fun r t => ∑ a, v a r t) := by
      simp only [collect,across,Finset.sum_add_distrib]
    _ = total f := congrArg collect (funext fun r => funext fun t => h r t)

variable [Fintype X] [Fintype Q] [DecidableEq X]

/-- Conditional receiver only. No aggregate fixed-point sum, group size
    or census number is an input. Linking the literal physical quotient
    and proving the per-actor fixed-space formula are separate tasks. -/
theorem from_actors (act : A → X → X) (q : X → Q)
    (onto : Function.Surjective q)
    (same : ∀ x y, q x = q y ↔ ∃ a, act a x = y)
    (right : ∀ a, ∃ e : Equiv.Perm A, ∀ b x, act (e b) x = act b (act a x))
    (row : A → Row) (slot : A → Slot) (ht : Typed row slot)
    (local_count : ∀ a, fixed act a = grid 5 (row a) (slot a)) :
    Fintype.card Q = 284041 := by
  have size : Fintype.card A = 2400 := by
    simpa using (aggregate row slot ht (fun _ _ => 1)).trans actors
  have eq : (∑ a, fixed act a) = 681698400 := by
    calc
      _ = ∑ a, grid 5 (row a) (slot a) :=
        Finset.sum_congr rfl fun a _ => local_count a
      _ = _ := (aggregate row slot ht (grid 5)).trans mass
  have h := fibre_average act q onto same right
  rw [eq,size] at h
  omega

end LegendrePairs.Order25.FourByFour
