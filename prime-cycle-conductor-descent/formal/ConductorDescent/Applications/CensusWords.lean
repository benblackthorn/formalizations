module

public import ConductorDescent.Applications.DigitCounts
public import ConductorDescent.Statements.CyclicPairs

/-!
# Fifth-root words on twenty-four sites

The words use additive coordinates for time and alphabet. The
histograms in `Valid` test the two rows and every corrected lag.
-/

public section

namespace ConductorDescent.Census

/-- An exponent word in additive notation. -/
abbrev Word := ZMod 24 → ZMod 5

/-- An ordered pair of exponent words. -/
abbrev Words := Word × Word

/-- An exponent word with the indexing of the complex rows. -/
@[expose]
def digits (w : Word) : CyclicTime 24 → Fin 5 := fun x => w x.toAdd

/-- Evaluate the two words at one fifth root. -/
@[expose]
noncomputable def evaluate (ζ : ℂ) (P : Words) : CyclicPair 24 :=
  (powerRow ζ (digits P.1), powerRow ζ (digits P.2))

/-- The number of occurrences of a residue. -/
@[expose]
def count (w : Word) (d : ZMod 5) : ℕ := (Finset.univ.filter fun x => w x = d).card

/-- A directed digit difference at a right lag. -/
@[expose]
def difference (w : Word) (t : ZMod 24) : Word := fun x => w x - w (x + t)

/-- The row histogram after adding the correction. -/
@[expose]
def Balanced (w : Word) : Prop := ∀ d, count w d + (if d = 0 then 1 else 0) = 5

/-- Both row tests and the directed lag tests. -/
@[expose]
def Valid (P : Words) : Prop :=
  Balanced P.1 ∧ Balanced P.2 ∧
    ∀ t, t ≠ 0 → ∀ d, count (difference P.1 t) d + count (difference P.2 t) d +
      (if d = 0 then 2 else 0) = 10

/-- Half a turn negates the digits in both rows. -/
@[expose]
def Half (P : Words) : Prop :=
  ∀ x, P.1 (x + 12) = -P.1 x ∧ P.2 (x + 12) = -P.2 x

theorem Valid.normalized {P : Words} (h : Valid P) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 5) :
    evaluate ζ P ∈ normalizedPairs 5 (CyclicTime 24) := by
  refine pair_of_digit_counts hζ (by decide) (digits P.1) (digits P.2) 5 ?_ ?_ ?_
  · exact h.1
  · exact h.2.1
  exact h.2.2

theorem evaluate_injective {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 5) :
    Function.Injective (evaluate ζ) := by
  intro P Q he
  have hi {a b : Word} (h : powerRow ζ (digits a) = powerRow ζ (digits b)) : a = b := by
    funext x
    exact ZMod.val_injective _ (hζ.pow_inj (a x).val_lt (b x).val_lt
      (congrFun h (Multiplicative.ofAdd x)))
  exact Prod.ext (hi (congrArg Prod.fst he)) (hi (congrArg Prod.snd he))

end ConductorDescent.Census
