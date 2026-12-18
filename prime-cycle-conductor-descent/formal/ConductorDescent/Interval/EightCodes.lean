module

public import ConductorDescent.Statements.EightRows
import ConductorDescent.Boundary.Roots
import ConductorDescent.Interval.Test

/-!
# Exponent counts for the three pairs of order eight

Use the same list of occurrences for a modular exponent code and for the
corresponding complex letters. The completed and corrected sums can then be
checked on their small multiplicity vectors.
-/

public section

namespace ConductorDescent.Interval.Eight

open Boundary

variable {k : ℕ} [NeZero k] {ζ : ℂ}

/-- Multiplicities of residues in a list. -/
@[expose]
def counts {I : Type} [Fintype I] (e : I → Fin k) (j : Fin k) : ℕ :=
  (Finset.univ.filter (fun i => e i = j)).card

/-- Sum the complex letters with the given multiplicities. -/
@[expose]
noncomputable def evaluate (ζ : ℂ) (m : Fin k → ℕ) : ℂ := ∑ j, (m j : ℂ) * ζ ^ j.val

/-- Add the zero exponent at the new occurrence. -/
@[expose]
def completed (e : Fin 8 → Fin k) (x : Option (CyclicTime 8)) : Fin k :=
  x.elim 0 (fun i => e i.toAdd)

/-- The corrected list in modular exponent notation. -/
@[expose]
def corrected (a b : Fin 8 → Fin k) (t : CyclicTime 8) :
    Option (CyclicTime 8) ⊕ Option (CyclicTime 8) → Fin k :=
  let j : Fin 8 := t.toAdd
  Sum.elim (completed fun x => a x - a (x + j))
    (completed fun x => b x - b (x + j))

variable {A B : CyclicTime 8 → ℂ} {a b : Fin 8 → Fin k}

/-- Whether the exponent code describes the row. -/
@[expose]
def Encodes (ζ : ℂ) (a : Fin 8 → Fin k) (A : CyclicTime 8 → ℂ) : Prop :=
  ∀ x, A x = ζ ^ (a x.toAdd).val

/-- The added occurrence has value one. -/
theorem completed_value (ha : Encodes ζ a A) (x : Option (CyclicTime 8)) :
    completedRow A x = ζ ^ (completed a x).val := by
  cases x with
  | none => exact (pow_zero ζ).symm
  | some i => exact ha i

private theorem product_value (h : IsPrimitiveRoot ζ k) (i j : Fin k) :
    ζ ^ i.val * star (ζ ^ j.val) = ζ ^ (i - j).val := by
  have hj : ζ ^ j.val ∈ roots k := letter_pow h.pow_eq_one
  rw [star_eq_inv (NeZero.ne k) hj, ← div_eq_mul_inv,
    div_eq_iff (letter_ne_zero (NeZero.ne k) hj), ← pow_add]
  refine Eq.trans ?_ (pow_mod_orderOf _ _)
  rw [← h.eq_orderOf, ← Fin.val_add, sub_add_cancel]

/-- Modular subtraction follows the right lag and fixes both added occurrences. -/
theorem corrected_value (h : IsPrimitiveRoot ζ k) (ha : Encodes ζ a A) (hb : Encodes ζ b B)
    (t : CyclicTime 8) (x : Option (CyclicTime 8) ⊕ Option (CyclicTime 8)) :
    correctedList A B t x = ζ ^ (corrected a b t x).val := by
  rcases x with (_ | i) | (_ | i)
  · exact (pow_zero ζ).symm
  · change A i * star (A (i * t)) = _
    rw [ha, ha]
    exact product_value h _ _
  · exact (pow_zero ζ).symm
  · change B i * star (B (i * t)) = _
    rw [hb, hb]
    exact product_value h _ _

omit [NeZero k] in
/-- A primitive root separates each pair of distinct residue codes. -/
theorem occurrences_code {I : Type} [Fintype I] {W : I → ℂ} {e : I → Fin k}
    (h : IsPrimitiveRoot ζ k) (hw : ∀ i, W i = ζ ^ (e i).val) (j : Fin k) :
    occurrences W (ζ ^ j.val) = counts e j := by
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter, hw, Finset.mem_univ, true_and]
  exact ⟨fun eq => Fin.ext (h.pow_inj (e i).isLt j.isLt eq), fun eq => by rw [eq]⟩

omit [NeZero k] in
private theorem sum_code {I : Type} [Fintype I] {W : I → ℂ} {e : I → Fin k}
    (hw : ∀ i, W i = ζ ^ (e i).val) : (∑ i, W i) = evaluate ζ (counts e) := by
  have mem : ∀ i ∈ (Finset.univ : Finset I), e i ∈ Finset.univ := fun _ _ => Finset.mem_univ _
  simp only [hw]
  rw [← Finset.sum_fiberwise_of_maps_to' mem (fun j => ζ ^ j.val)]
  simp [evaluate, counts]

private theorem row_of_completed (ha : Encodes ζ a A) (s : evaluate ζ (counts (completed a)) = 0) :
    rowSum A = -1 := by
  have eq := (sum_code (completed_value ha)).trans s
  rw [Fintype.sum_option] at eq
  exact eq_neg_of_add_eq_zero_right eq

/-- The three vanishing tests give a normalized pair, including every right lag. -/
theorem normalized (h : IsPrimitiveRoot ζ k) (ha : Encodes ζ a A) (hb : Encodes ζ b B)
    (s : evaluate ζ (counts (completed a)) = 0) (r : evaluate ζ (counts (completed b)) = 0)
    (lag : ∀ t : CyclicTime 8, t ≠ 1 → evaluate ζ (counts (corrected a b t)) = 0) :
    (A, B) ∈ normalizedPairs k (CyclicTime 8) := by
  have letters (e : Fin 8 → Fin k) (W : CyclicTime 8 → ℂ) (hw : Encodes ζ e W) :
      IsRow k W := fun x => hw x ▸ letter_pow h.pow_eq_one
  refine ⟨⟨letters _ _ ha, letters _ _ hb, ?_⟩, row_of_completed ha s, row_of_completed hb r⟩
  intro t ht
  have eq := (sum_code (corrected_value h ha hb t)).trans (lag t ht)
  rw [corrected_sum] at eq
  exact eq_neg_of_add_eq_zero_right eq

end ConductorDescent.Interval.Eight
