module

public import BHP12ClockZero
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.SetTheory.Cardinal.Finite

public section

/- Counting only. The physical shift, its surjectivity, the tag homomorphism
   on its actual kernel, the image identification and the four-way kernel
   coordinates are inputs; no cardinality or finiteness is assumed. -/
namespace Butson.DirectionLaw.Exceptional.Words.ClockSize

/-- Restrict a profile on the five clock sites to its first four values. -/
private def firstFour (p : F → Q) : Fin 4 → Q :=
  fun i => p ⟨i.val, Nat.lt_trans i.isLt (by decide : 4 < 5)⟩

/-- Sum of the four tags determining the last tag in a zero-sum profile. -/
private def partialSum (p : Fin 4 → Q) : Q := p 0 + p 1 + p 2 + p 3

/-- Extend four tags to a zero-sum profile by inserting the negative of their total. -/
private def complete (p : Fin 4 → Q) (i : F) : Q :=
  if h : i.val < 4 then p ⟨i.val, h⟩ else -partialSum p

private theorem complete_zero (p : Fin 4 → Q) : sum5 (complete p) = zeroQ := by
  change p 0 + (p 1 + (p 2 + (p 3 + -partialSum p))) = (0 : Q)
  rw [← add_assoc, ← add_assoc, ← add_assoc]
  exact add_neg_cancel (partialSum p)

private theorem recover (p : F → Q) (h : sum5 p = zeroQ) : complete (firstFour p) = p := by
  change p 0 + (p 1 + (p 2 + (p 3 + p 4))) = (0 : Q) at h
  rw [← add_assoc, ← add_assoc, ← add_assoc] at h
  change partialSum (firstFour p) + p 4 = 0 at h
  funext i
  rcases i with ⟨i, hi⟩
  by_cases h4 : i < 4
  · simp only [complete, dite_eq_left h4, firstFour]
  · have eq : i = 4 := Nat.le_antisymm (Nat.le_of_lt_succ hi) (Nat.le_of_not_gt h4)
    subst i
    have e := neg_add_cancel_left (partialSum (firstFour p)) (p 4)
    rw [h, add_zero] at e
    exact e

/-- Five tags of total zero are specified freely by their first four values. -/
def zeroEquiv : {q : F → Q // sum5 q = zeroQ} ≃ (Fin 4 → Q) where
  toFun p := firstFour p.val
  invFun p := ⟨complete p, complete_zero p⟩
  left_inv p := Subtype.ext (recover p.val p.property)
  right_inv p := by
    funext i
    change complete p ⟨i.val, Nat.lt_trans i.isLt (by decide : 4 < 5)⟩ = p i
    simp only [complete, dite_eq_left i.isLt]

theorem image_card {K : Type*} [Group K] (lanes : K →* Multiplicative (F → Q))
    (image : ∀ q : F → Q, Multiplicative.ofAdd q ∈ lanes.range ↔ Visible q) :
    Nat.card lanes.range = 6 ^ 4 := by
  let e : ↥lanes.range ≃ {q : F → Q // sum5 q = zeroQ} :=
    { toFun := fun y => ⟨y.val.toAdd, (exact_sum y.val.toAdd).mp ((image y.val.toAdd).mp (by
        rw [ofAdd_toAdd]
        exact y.property))⟩
      invFun := fun q => ⟨Multiplicative.ofAdd q.val,
        (image q.val).mpr ((exact_sum q.val).mpr q.property)⟩
      left_inv := fun y => Subtype.ext (ofAdd_toAdd y.val)
      right_inv := fun q => Subtype.ext (toAdd_ofAdd q.val) }
  rw [Nat.card_congr (e.trans zeroEquiv)]
  change Nat.card (Fin 4 → Fin 3 × Fin 2) = 6 ^ 4
  simp only [Nat.card_fun, Nat.card_prod, Nat.card_fin]

theorem sizes {G : Type*} [Group G]
    (shift : G →* Multiplicative F) (onto : Function.Surjective shift)
    (lanes : ↥shift.ker →* Multiplicative (F → Q))
    (image : ∀ q : F → Q, Multiplicative.ofAdd q ∈ lanes.range ↔ Visible q)
    (coords : ↥lanes.ker ≃ (F → Fin 4)) :
    Nat.card lanes.ker = 4 ^ 5 ∧ Nat.card lanes.range = 6 ^ 4 ∧
    Nat.card shift.ker = 4 ^ 5 * 6 ^ 4 ∧ Nat.card G = 6635520 := by
  have hv : Nat.card lanes.ker = 4 ^ 5 := by
    rw [Nat.card_congr coords]
    change Nat.card (Fin 5 → Fin 4) = 4 ^ 5
    simp only [Nat.card_fun, Nat.card_fin]
  have hq := image_card lanes image
  have hk : Nat.card shift.ker = 4 ^ 5 * 6 ^ 4 := by
    rw [← Subgroup.card_ker_mul_card_range lanes, hv, hq]
  have hc : Nat.card (Multiplicative F) = 5 :=
    (Nat.card_congr (Multiplicative.toAdd : Multiplicative F ≃ F)).trans (Nat.card_fin 5)
  refine ⟨hv, hq, hk, ?_⟩
  rw [← Subgroup.card_ker_mul_card_of_surjective (f := shift) onto, hk, hc]; decide

end Butson.DirectionLaw.Exceptional.Words.ClockSize
