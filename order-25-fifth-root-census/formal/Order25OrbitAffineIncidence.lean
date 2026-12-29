module

public import Order25OrbitAffineClasses
import Order25OrbitAffineAverage
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

/- Each fixed class has total weight 400, even at points with a large
   stabilizer. All sums on Grid below are symbolic: never reduce them. -/
namespace LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale.Affine

/-- Count the affine pairs that carry the transposed grid back to its original value. -/
def mass (x : Grid) : ℕ :=
  ∑ p : Pair, if x=act p (tr x) then (1 : ℕ) else 0

theorem original_count (p : Pair) :
    (∑ x : Grid, if x=act p (tr x) then (1 : ℕ) else 0) =
      orderedCount p.1 p.2 := by
  let := orderedTable p.1 p.2
  exact (indicator (fun x : Grid => x=act p (tr x))).trans
    (Fintype.card_congr (toCrossed p.1 p.2).symm)

theorem ordered_mass :
    (∑ x : Grid, mass x) = Fintype.card Pair * 820 := by
  unfold mass
  rw [Finset.sum_comm]
  refine Eq.trans (b := ∑ p : Pair, orderedCount p.1 p.2) ?_ ?_
  · exact Finset.sum_congr rfl (fun p _ => original_count p)
  · rw [Fintype.sum_prod_type' orderedCount,Fintype.card_prod]
    simp only [each_row,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,card_aff]
    decide

section
variable [DecidableEq Classes]

/-- The fixed-pair count of a grid restricted to a specified affine orbit. -/
def portion (q : Classes) (x : Grid) : ℕ := if cl x=q then mass x else 0

/-- In a fixed class, take any route from the chosen representative
    to the transpose of x and permute the entire ordered actor fibre. -/
theorem reindex_class (q : Classes) (fixed : turnClass q=q) (x : Grid) :
    portion q x = ∑ a : Pair, if x=act a (rep q) then (1 : ℕ) else 0 := by
  by_cases hx : cl x=q
  · have sameClass : cl (rep q) = cl (tr x) := by
      rw [rep_cl,← turn_cl,hx,fixed]
    obtain ⟨l,hl⟩ := same.mp sameClass
    have transport (p : Pair) : act p (tr x) = act (rightShear l p) (rep q) := by
      rw [← hl,act_act]
    unfold portion
    rw [ite_eq_left hx]
    unfold mass
    simp only [transport]
    exact Equiv.sum_comp (rightShear l)
      (fun a => if x=act a (rep q) then (1 : ℕ) else 0)
  · have no (a : Pair) : x ≠ act a (rep q) := by
      intro e
      apply hx
      rw [e,within,rep_cl]
    simp [portion,hx,no]

theorem empty_class (q : Classes) (notFixed : turnClass q≠q) (x : Grid) :
    portion q x = 0 := by
  by_cases hx : cl x=q
  · have no (a : Pair) : x ≠ act a (tr x) := by
      intro e
      have eq : cl x = cl (tr x) := (congrArg cl e).trans (within a (tr x))
      apply notFixed
      rw [← hx,turn_cl]
      exact eq.symm
    simp [portion,hx,mass,no]
  · simp [portion,hx]

theorem class_fibre (q : Classes) :
    (∑ x : Grid, portion q x) =
      (if turnClass q=q then (1 : ℕ) else 0) * Fintype.card Pair := by
  by_cases h : turnClass q=q
  · simp only [reindex_class q h]
    rw [Finset.sum_comm]
    simp [h]
  · simp [empty_class q h,h]

end

theorem incidence :
    (∑ x : Grid, mass x) = stableNumber * Fintype.card Pair := by
  classical
  let : Fintype Classes := classTable
  let : Fintype StableClasses := stableTable
  have counted : (∑ q : Classes, if turnClass q=q then (1 : ℕ) else 0) =
      stableNumber := indicator (fun q : Classes => turnClass q=q)
  calc
    _ = ∑ x : Grid, ∑ q : Classes, portion q x := by simp [portion]
    _ = ∑ q : Classes, ∑ x : Grid, portion q x := Finset.sum_comm
    _ = ∑ q : Classes, (if turnClass q=q then (1 : ℕ) else 0) * Fintype.card Pair :=
      Finset.sum_congr rfl (fun q _ => class_fibre q)
    _ = _ := by rw [← Finset.sum_mul,counted]

/-- Fixed classes of the projected chart. -/
theorem fixed_classes : stableNumber = 820 := by
  have cap : Fintype.card Pair = 400 := by
    rw [Fintype.card_prod,card_aff]
  have eq := incidence.symm.trans ordered_mass
  rw [cap, Nat.mul_comm 400] at eq
  exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 400) eq

end LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale.Affine
