module

public import ConductorDescent.Statements.CyclicPairs
public import ConductorDescent.Statements.HeightData
import Mathlib.Tactic.FinCases

/-!
# A binary test of the four-cycle predicate

At order seven each row has two slots at height one. The mark and a
further slot stay at height zero. This instance is outside the open range
of primes at least eleven.
-/

public section

namespace ConductorDescent.Interval

namespace BinaryHeights

/-- The cyclic group of order seven indexing each binary row. -/
abbrev Time := CyclicTime 7
/-- The two rows of occurrences, each extended by one correction. -/
abbrev Occ := Option Time ⊕ Option Time

/-- True denotes the letter −1. -/
@[expose] def bit (b : Bool) (x : Time) : Bool :=
  if b then ![true, true, false, true, false, false, true] x.toAdd
  else ![true, true, false, false, true, false, true] x.toAdd

/-- Slot of x in row b, with none for the marked slot. -/
@[expose] def mark (b : Bool) (x : Time) : Option (Fin 3) :=
  if b then ![none, some 0, some 0, some 1, some 2, some 1, some 2] x.toAdd
  else ![none, some 2, some 0, some 2, some 0, some 1, some 1] x.toAdd

/-- Heights of the three unmarked slots in either row. -/
@[expose] def triple : Fin 3 → ℤ := ![1, 1, 0]

/-- Height at x in row b, with height zero on the marked slot. -/
@[expose] def ht (b : Bool) (x : Time) := (mark b x).elim 0 triple

/-- The two height functions used in the binary example. -/
@[expose] def U : SiteHeights Time := (ht false, ht true)

/-- Decode false as the complex unit 1 and true as −1. -/
@[expose] def sign (v : Bool) : ℂ := if v then -1 else 1

/-- The binary letter at time x in row b. -/
@[expose] def W (b : Bool) (x : Time) : ℂ := sign (bit b x)

/-- The ordered pair of binary rows on the seven times. -/
@[expose] def P : OrderedRows Time := (W false, W true)

/-- Read the two printed binary rows in cyclic time order. -/
theorem printed_words :
    ((fun x : Time => ![-1, -1, 1, 1, -1, 1, -1] x.toAdd),
     (fun x : Time => ![-1, -1, 1, -1, 1, 1, -1] x.toAdd)) = P := by
  apply Prod.ext <;> funext x
  · change ![-1, -1, 1, 1, -1, 1, -1] x.toAdd =
      sign (![true, true, false, false, true, false, true] x.toAdd)
    generalize x.toAdd = i
    change Fin 7 at i
    fin_cases i <;> rfl
  · change ![-1, -1, 1, -1, 1, 1, -1] x.toAdd =
      sign (![true, true, false, true, false, false, true] x.toAdd)
    generalize x.toAdd = i
    change Fin 7 at i
    fin_cases i <;> rfl

theorem squares (v : Bool) : sign v ∈ roots 2 := by
  change sign v ^ 2 = 1
  cases v <;> simp [sign]

theorem both {z : ℂ} (hz : z ∈ roots 2) : ∃ v, sign v = z := by
  rcases sq_eq_one_iff.mp hz with h|h
  · exact ⟨false, h.symm⟩
  · exact ⟨true, h.symm⟩

theorem separate : Function.Injective sign := by
  rintro (_|_) (_|_) <;> simp [sign] <;> norm_num

/-- The two sign bits correspond bijectively to the square roots of unity. -/
@[expose] noncomputable def letters : Bool ≃ ↥(roots 2) :=
  Equiv.ofBijective (fun v => ⟨sign v, squares v⟩)
    ⟨fun _ _ eq => separate (congrArg Subtype.val eq), by
      rintro ⟨z, hz⟩
      obtain ⟨v, eq⟩ := both hz
      exact ⟨v, Subtype.ext eq⟩⟩

private def chart (b : Bool) (i : Option Time) : Option (Fin 3) × Bool :=
  i.elim (none, false) fun x => (mark b x, bit b x)

private theorem bij : ∀ b, Function.Bijective (chart b) := by
  unfold Function.Bijective Function.Injective Function.Surjective
  decide

/-- The added occurrence is in slot zero of the displayed binary rows. -/
theorem cycles (b : Bool) : CycleHeights 2 (W b) (ht b) triple := by
  let f := Equiv.ofBijective (chart b) (bij b)
  let e := (f.trans ((Equiv.refl _).prodCongr letters)).symm
  refine ⟨e, rfl, ?_⟩
  have point (y) : completedRow (W b) (e y) = y.2.val ∧
      (e y).elim 0 (ht b) = y.1.elim 0 triple := by
    obtain ⟨i, rfl⟩ := e.symm.surjective y
    rw [e.apply_symm_apply]
    cases i <;> exact ⟨rfl, rfl⟩
  exact fun i z => point (i,z)

end BinaryHeights

end ConductorDescent.Interval
