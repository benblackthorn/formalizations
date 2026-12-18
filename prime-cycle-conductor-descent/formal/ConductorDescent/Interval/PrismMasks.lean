module

public import ConductorDescent.Interval.PrismSecond
public import ConductorDescent.Interval.ThirdTally

/-!
# The double colours on a three-point quotient

A colour with two occurrences has a centre. Either both
occurrences are there, or one occurs at each other time.
The seven bits of a mask record the first alternative.
-/

public section

namespace ConductorDescent.Interval.Prism

universe u v

open Finset Digits

/-- Seven centres, indexed by colour. -/
abbrev Code := Fin 7 → Fin 3

/-- A pair at its centre or at the two other times. -/
@[expose]
def copies (y : Fin 3) (d : Bool) : Nine.Triple :=
  if y = 0 then (if d then (2,0,0) else (0,1,1))
  else if y = 1 then (if d then (0,2,0) else (1,0,1))
  else if d then (0,0,2) else (1,1,0)

/-- The word described by the centres and the mask. -/
@[expose]
def unmarked (r : Code) (m : ℕ) : List Nine.Triple :=
  colours.map fun i => copies (r i) (m.testBit i.val)

/-- Sum of squares of three time populations. -/
@[expose]
def size (r : Code) (m : ℕ) : ℕ :=
  Third.square (total (unmarked r m))

/-- The two grades of size fourteen give a joint sum of squares of 140. -/
@[expose]
def options (r : Code) : List (ℕ × ℕ × Packet) :=
  ((List.range 128).filter fun m => decide (size r m ≤ 74)).map fun m =>
    (m,size r m,packet (unmarked r m))

/-- Every compatible pair must be one of the indicated exceptions. -/
@[expose]
def accounts (r : Code) (xs : List (ℕ × ℕ)) : Bool :=
  let right := options (-r)
  (options r).all fun a => right.all fun b =>
    a.2.1 + b.2.1 != 140 || !feasible a.2.2 b.2.2 || decide ((a.1,b.1) ∈ xs)

/-- The centre is minus the sum in characteristic three. -/
@[expose]
noncomputable def centre (A : Grid) : Code :=
  fun c => -angle (fun y => A y (join 1 c))

private theorem mark {x : Nine.Triple} (n : number x = 2) :
    x = copies (-(x.2.1 • (1 : Fin 3) + x.2.2 • (2 : Fin 3))) (doubled x) := by
  have t : ∀ a b c : Fin 3,
      let w := (a.val,b.val,c.val)
      number w = 2 → w = copies (-(b.val • (1 : Fin 3) + c.val • (2 : Fin 3)))
        (doubled w) := by decide +kernel
  rcases x with ⟨a,b,c⟩
  simp only [number] at n
  exact t ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ n

private theorem bits (f : Fin 7 → Bool) :
    ∃ m ∈ List.range 128, ∀ i : Fin 7, m.testBit i.val = f i := by
  let n (b : Bool) := if b then 1 else 0
  let encode (a b c d e g h : Bool) :=
    n a + 2*n b + 4*n c + 8*n d + 16*n e + 32*n g + 64*n h
  have h : ∀ a b c d e g h : Bool, let m := encode a b c d e g h
      m < 128 ∧ ∀ i : Fin 7, m.testBit i.val = ![a,b,c,d,e,g,h] i := by
    unfold encode n
    decide +kernel
  obtain ⟨s,t⟩ := h (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6)
  refine ⟨_,List.mem_range.mpr s,fun i => (t i).trans ?_⟩
  fin_cases i <;> rfl

theorem described {A : Grid} {D : Strip} (a : Frame 9 (counts (0,1,1) 1) A D) :
    ∃ m ∈ List.range 128, line A 1 = unmarked (centre A) m := by
  obtain ⟨m,hi,b⟩ := bits fun c => doubled (profile A 1 c)
  refine ⟨m,hi,?_⟩
  unfold line unmarked
  refine List.map_congr_left fun i _ => ?_
  have n : number (profile A 1 i) = 2 := by
    simpa [counts] using (number_eq a 1 i)
  have e := mark n
  rw [b]
  have t : centre A i = -((profile A 1 i).2.1 • (1 : Fin 3) +
      (profile A 1 i).2.2 • (2 : Fin 3)) := by
    rw [centre, angle, ← (Multiplicative.ofAdd : Fin 3 ≃ Nine.Three).sum_comp
      (fun y => A y (join 1 i) • y.toAdd), Fin.sum_univ_three]
    simp [profile]
  rw [t]
  exact e

end ConductorDescent.Interval.Prism
