module

public import BHMainPlantPatch
public import BHMainPlantCharacters
public import BHT11LevelsStatement
public import BHT1LiteralGroup
public import BHT1LiteralIndex
public import Mathlib.Data.Fintype.Option
import BHP2PhysicalIndex
import BHP2PairedDiagonal
import BHMainPlantCompletion
import BHMainPlantPhysical
import Mathlib.Data.Fintype.Card

public section

noncomputable section
namespace BHP2Finite.Series
open Filter Topology
open BHMain.Plant BHMain.Plant.Fourier
open Butson.TensorScale.Literal
open Butson.SheetMeasure.Physical (Balanced)
open Butson.SheetMeasure.Moments (tensor)
open BHT11Levels (attainable)

/-- Coordinate set at the stage with auxiliary path length `m(n+1)`. -/
abbrev Width (m n : ℕ) := Patch.Coord (m * (n+1))
/-- A family of fibre permutations at every stage of increasing width. -/
abbrev Boards (m : ℕ) := ∀ n : ℕ, Family m (Width m n)
/-- One marked word for each stage and each tensor height. -/
abbrev Marks (m : ℕ) := ∀ i r : ℕ, Fin r → Cell m (Width m i)

variable {m : ℕ} [NeZero m] {ζ : ℂ} {u v : ZMod m}

/-- Exact level and finiteness of both closed groups for the given matrix. -/
@[expose] def limited (hz : IsPrimitiveRoot ζ m)
    {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (A : Matrix I I ℂ) : Prop :=
  IsLeast (attainable A) m ∧
    ∃ (ht : ∀ i j, A i j ^ m = 1) (hb : Balanced A),
      Finite ↥(joint A hz ht hb) ∧ Finite ↥(cyclic A hz ht hb)

/-- Select a stage and a height above `n` for each `n` so both paired shares tend to zero. -/
@[expose] def ratios (z : ℂ) (P : Boards m) (a : Marks m) : Prop :=
  let X := fun i => full Complex.ofRealHom (pair (H (P i) z))
  let Y := fun i => full (Rat.castHom ℂ) (pair (H (P i) z))
  let X' := fun i => primed Complex.ofRealHom (pair (H (P i) z)) (a i)
  let Y' := fun i => primed (Rat.castHom ℂ) (pair (H (P i) z)) (a i)
  ∃ h r : ℕ → ℕ,
    (∀ n, n < r n ∧ 0 < X (h n) (r n) ∧ 0 < X' (h n) (r n)) ∧
    Tendsto (fun n => Y (h n) (r n) / X (h n) (r n)) atTop (𝓝 (0 : ℝ)) ∧
    Tendsto (fun n => Y' (h n) (r n) / X' (h n) (r n)) atTop (𝓝 (0 : ℝ))

private theorem size (hu : u ≠ 1) (n : ℕ) :
    2 ≤ Fintype.card (Axis m (Width m n)) := by
  let f : Fin 2 → Axis m (Width m n) := fun i => (if i.val = 0 then u else 1, 0)
  have hf : Function.Injective f := by
    intro i j eq
    have eq' := congrArg Prod.fst eq
    change (if i.val = 0 then u else 1) = (if j.val = 0 then u else 1) at eq'
    apply Fin.ext
    by_cases hi : i.val = 0
    · by_cases hj : j.val = 0
      · exact hi.trans hj.symm
      · rw [ite_eq_left hi, ite_eq_right hj] at eq'
        exact (hu eq').elim
    · by_cases hj : j.val = 0
      · rw [ite_eq_right hi, ite_eq_left hj] at eq'
        exact (hu eq'.symm).elim
      · have one_i : i.val = 1 :=
          le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.pos_of_ne_zero hi)
        have one_j : j.val = 1 :=
          le_antisymm (Nat.le_of_lt_succ j.isLt) (Nat.pos_of_ne_zero hj)
        exact one_i.trans one_j.symm
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf

/-- The chosen seeds have finite physical groups. All their positive paired powers
    have exact level m. The group assertion for powers is treated separately. -/
theorem family (hz : IsPrimitiveRoot ζ m) (uv : u*v = 1) (hu : u ≠ 1) (hn : u ≠ -1) :
    ∃ P : Boards m,
      (∀ n, limited hz (H (P n) ζ) ∧
        ∀ r : ℕ, 0 < r →
          let A := tensor r (pair (H (P n) ζ))
          Balanced A ∧ (∀ i j, A i j ^ m = 1) ∧ IsLeast (attainable A) m) ∧
      ∀ a : Marks m, ratios ζ P a := by
  have start (n : ℕ) : ∃ P : Family m (Width m n),
      Plan P (Patch.axis m (m*(n+1))) (Patch.lane m (m*(n+1))) v (m*(n+1)) :=
    Patch.supply uv hu hn (Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne m)) (Nat.succ_pos n))
  let P : Boards m := fun n => Classical.choose (start n)
  have ht (n : ℕ) := (Test.original hz (P n)).2.1
  have hb (n : ℕ) := (Test.original hz (P n)).1
  have stock (n : ℕ) := PhysicalGroup.large hz (P n) (ht n) (hb n)
    (Classical.choose_spec (start n)) uv
  refine ⟨P, ?_, ?_⟩
  · intro n
    exact ⟨⟨(Test.original hz (P n)).2.2, ht n, hb n, (stock n).1, (stock n).2.1⟩,
      fun _ hr => Test.tower hz (P n) hr⟩
  · intro a
    obtain ⟨h, r, pos, fullLim, markLim⟩ :=
      BHP2Finite.diagonal hz (fun i => Axis m (Width m i)) (fun i => H (P i) ζ) ht hb (size hu) a
        (fun n => ⟨n, lt_trans (Nat.lt_succ_self n) (stock n).2.2⟩)
    exact ⟨h, r, fun n => (pos n).2, fullLim, markLim⟩

end BHP2Finite.Series
