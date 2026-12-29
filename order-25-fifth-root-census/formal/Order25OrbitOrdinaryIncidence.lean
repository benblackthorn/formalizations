module

public import Order25OrbitAffineClasses
import Order25OrbitAffineAverage
import Order25OrbitOrdinaryAverage

public section

/- Reindex the actual fibre at each Grid by any route from its class
   representative. No quotient class is assumed to have size 400. -/
namespace LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale.Affine.Plain

/-- The number of pairs of affine maps stabilizing a given grid. -/
def ordinaryMass (x : Grid) : ℕ :=
  ∑ p : Pair, if x=act p x then (1 : ℕ) else 0

theorem label_sum :
    (∑ x : Grid, ordinaryMass x) = Fintype.card Pair * 5536 := by
  unfold ordinaryMass
  rw [Finset.sum_comm]
  refine Eq.trans ?_ ordinary_average
  exact Finset.sum_congr rfl (fun p _ => indicator (fun x : Grid => x=act p x))

section
variable [DecidableEq Classes]

/-- Count stabilizing pairs only for grids in the specified orbit. -/
def piece (q : Classes) (x : Grid) : ℕ := if cl x=q then ordinaryMass x else 0

theorem permute_actor (q : Classes) (x : Grid) :
    piece q x = ∑ a : Pair, if x=act a (rep q) then (1 : ℕ) else 0 := by
  by_cases hx : cl x=q
  · have sameClass : cl (rep q) = cl x := (rep_cl q).trans hx.symm
    obtain ⟨l,hl⟩ := same.mp sameClass
    have transport (p : Pair) : act p x = act (rightShear l p) (rep q) := by
      rw [← hl,act_act]
    unfold piece
    rw [ite_eq_left hx]
    unfold ordinaryMass
    simp only [transport]
    exact Equiv.sum_comp (rightShear l)
      (fun a => if x=act a (rep q) then (1 : ℕ) else 0)
  · have no (a : Pair) : x ≠ act a (rep q) := by
      intro e
      apply hx
      rw [e,within,rep_cl]
    simp [piece,hx,no]

theorem per_class (q : Classes) : (∑ x : Grid, piece q x) = Fintype.card Pair := by
  simp only [permute_actor]
  rw [Finset.sum_comm]
  simp

end

theorem class_sum :
    (∑ x : Grid, ordinaryMass x) = @Fintype.card Classes classTable * Fintype.card Pair := by
  classical
  let : Fintype Classes := classTable
  calc
    _ = ∑ x : Grid, ∑ q : Classes, piece q x := by simp [piece]
    _ = ∑ q : Classes, ∑ x : Grid, piece q x := Finset.sum_comm
    _ = ∑ _q : Classes, Fintype.card Pair :=
      Finset.sum_congr rfl (fun q _ => per_class q)
    _ = _ := by simp

theorem grid_card : @Fintype.card Classes classTable = 5536 := by
  have cap : Fintype.card Pair = 400 := by
    rw [Fintype.card_prod,card_aff]
  have eq := class_sum.symm.trans label_sum
  rw [cap, Nat.mul_comm 400] at eq
  exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 400) eq

end LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale.Affine.Plain
