module

public import ConductorDescent.Interval.Peak.TwoCuts
public import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Tactic.FinCases

/-!
# Unequal speeds on 43 sites before imposing colour balance
-/

public section

namespace ConductorDescent.Interval.Peak

open Finset
open scoped Classical

universe u

variable {G : Type u} [Group G] [Fintype G] {p : ℕ}

open Boundary

namespace Balanced.FortyThree

/-- The additive group of residues modulo 43 written multiplicatively. -/
abbrev Time := Multiplicative (ZMod 43)

/-- The first two blocks partition zero and the nonsquares. -/
@[expose] def tag (x : Time) : Idx :=
  let v : Fin 43 → Idx :=
    ![some 0,none,some 0,some 0,none,some 0,none,some 0,
      some 0,none,none,none,some 0,none,none,none,
      none,some 2,some 0,some 0,some 0,some 2,some 0,some 2,
      some 2,some 2,some 1,some 1,some 1,some 1,some 1,some 2,
      some 1,some 1,some 1,some 2,some 2,some 1,some 2,some 1,
      some 2,some 2,some 1]
  v x.toAdd

theorem sizes : Blocks 11 tag := by
  unfold Blocks
  decide +kernel

private def kept (x : Time) : Bool := tag x == some 0 || tag x == some 1

theorem nonsquares : ∀ x : Time, (tag x = some 0 ∨ tag x = some 1) ↔
    ¬ ∃ y : ZMod 43, y ≠ 0 ∧ y*y = x.toAdd := by
  decide +kernel

private theorem count : ∀ t : Time, t ≠ 1 →
    (univ.filter (fun x => kept x && kept (x*t))).card = 11 := by
  decide +kernel

theorem overlap (x : ℤ) (o : Odd x) (t : Time) (ne : t ≠ 1) :
    cuts (moving tag ![x,x,0]) (moving tag ![x,x,0]) t = 11 := by
  have val (i : Idx) : Odd (i.elim 0 ![x,x,0]) ↔ i = some 0 ∨ i = some 1 := by
    fin_cases i <;> simp [o]
  rw [← count t ne]
  unfold cuts
  apply congrArg Finset.card
  ext z
  simp [moving,oddSites,kept,val]

theorem two (x : ℤ) (o : Odd x) : Two ![x,x,0] := by
  rw [Two,oddSites,card_filter,Fin.sum_univ_three]
  simp [o]

theorem pass (x : ℤ) (o : Odd x) {d : ℤ} (hd : d ≠ 0) (t : Time) :
    11 ∣ transitions tag ![x,x,0] d t := by
  have mt : MatchesTriple ![x,x,0] ![x,x,0] := ⟨Equiv.refl _,.inl rfl⟩
  rw [count_cuts tag mt o t hd]
  split
  · exact regular_dvd (card_moving (by decide : 0 < 11) sizes (two x o)) (overlap x o) t
  exact dvd_zero _

/-- A joint witness to all the uncoloured hypotheses with speeds one and three. -/
theorem witness : Blocks 11 tag ∧ Two ![1,1,0] ∧ Two ![3,3,0] ∧
    ∀ d : ℤ, d ≠ 0 → ∀ t : Time,
      11 ∣ transitions tag ![1,1,0] d t + transitions tag ![3,3,0] d t :=
  ⟨sizes,two 1 (by decide),two 3 (by decide),fun _ hd t =>
    dvd_add (pass 1 (by decide) hd t) (pass 3 (by decide) hd t)⟩

end Balanced.FortyThree

end ConductorDescent.Interval.Peak
