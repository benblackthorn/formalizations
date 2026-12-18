module

public import ConductorDescent.Support.Nineteen.LagTotals
public import ConductorDescent.Interval.NineteenSites
import ConductorDescent.Support.Nineteen.SevenPhases
public import ConductorDescent.Support.Orders
import ConductorDescent.Support.Ratios
import ConductorDescent.Support.Crossings
import ConductorDescent.Support.Base
import ConductorDescent.Interval.SignedExpense

/-!
# Counting the composite-order entries in one direction
-/

public section

namespace ConductorDescent.Statements

open Order19 Boundary
open scoped Classical

namespace Order19

open Finset
open Interval.Nineteen (Pair Division)

variable {k q s : ℕ} {A B : Row} {R : Lags} {S T : Finset Time}

theorem Pair_large (pair : Pair k A B) : 1 < k := by
  have := Nat.le_of_dvd pair.odd.pos (Pair_five pair)
  omega

theorem InverseLags.swap (lags : InverseLags k A B R) : InverseLags k B A R := by
  refine ⟨lags.1,fun t ne => ?_,lags.2.2⟩
  rw [Interval.SignedEven.corrected_swap]
  exact lags.2.1 t ne

private theorem image_block (block : CycleBlock A q S) : CycleBlock id q (S.image A) := by
  refine ⟨block.1.image _,Set.injOn_id _,?_⟩
  intro x hx y hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  exact block.2.2 i hi j hj

private theorem order_split {U V : Finset ℂ} (d : Disjoint U V)
    (hk : 0 < k) (hs : ∀ x ∈ U, x ∈ roots k) (ht : ∀ y ∈ V, y ∈ roots k) :
    U.card * V.card = ((ratioList U V).filter fun z => (orderOf z).Prime).card +
      ((ratioList U V).filter compositeOrder).card := by
  let prime (z : ℂ) := (orderOf z).Prime
  let X := ratioList U V
  have split := congrArg Multiset.card (Multiset.filter_add_not prime X)
  have eq : X.filter (fun z => ¬ prime z) = X.filter compositeOrder := by
    apply Multiset.filter_congr
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := ratio_pair.mp hz
    have ne : x / y ≠ 1 := by
      intro e
      have same := (div_eq_one_iff_eq (letter_ne_zero hk.ne' (ht y hy))).mp e
      exact disjoint_left.mp d hx (same.symm ▸ hy)
    have he : (x / y) ^ k = 1 := by rw [div_pow,hs x hx,ht y hy,div_one]
    exact (and_iff_right (nontrivial_order hk he ne)).symm
  rw [Multiset.card_add,eq] at split
  exact (show U.card * V.card = X.card by simp [X,ratioList]).trans split.symm

theorem composite_charge (pair : Pair k A B) (lags : InverseLags k A B R)
    (p : q.Prime) (r : s.Prime) (diff : q ≠ s) (dq : q ∣ k) (ds : s ∣ k)
    (dis : Disjoint S T) (a : CycleBlock A q S) (b : CycleBlock A s T) :
    ((ratioList (S.image A) (T.image A)).filter compositeOrder).card ≤ totalNonbase R := by
  have cap := (crossing_cost Time k q s (Pair_large pair) pair.odd p r diff dq ds A B
    pair.row pair.swap.row S T dis a b).2 R lags.2.1
  rw [nonbase_sum lags]
  refine cap.trans_eq ?_
  unfold offlags
  apply sum_congr rfl
  intro t _
  unfold nonbase Base
  rw [List.countP_eq_length_filter]
  refine congrArg (fun p : CycleData → Bool => ((R t).filter p).length) ?_
  funext c
  exact decide_eq_decide.mpr Iff.rfl

theorem rectangle_budget (pair : Pair k A B) (lags : InverseLags k A B R)
    (p : q.Prime) (r : s.Prime) (diff : q ≠ s) (dq : q ∣ k) (ds : s ∣ k)
    (dis : Disjoint S T) (a : CycleBlock A q S) (b : CycleBlock A s T) :
    (S.card - 1) * (T.card - 1) ≤ totalNonbase R ∧
    (Disjoint (S.image A) (T.image A) → 2 ≤ S.card → 2 ≤ T.card →
      S.card * T.card ≤ max S.card T.card + totalNonbase R) ∧
    ((∃ x ∈ S, ∃ y ∈ T, (A x / A y) ^ (q * s) ≠ 1) →
      S.card * T.card ≤ 1 + totalNonbase R) := by
  have hs (x) (hx : x ∈ S.image A) : x ∈ roots k := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact pair.row i
  have ht (x) (hx : x ∈ T.image A) : x ∈ roots k := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact pair.row i
  obtain ⟨_,common,low,upper,off⟩ := rectangle_orders k q s (Pair_large pair) pair.odd p r
    diff dq ds _ _ (image_block a) (image_block b) hs ht
  have cap := composite_charge pair lags p r diff dq ds dis a b
  rw [card_image_of_injOn a.2.1,card_image_of_injOn b.2.1] at low upper
  refine ⟨low.trans cap,?_,?_⟩
  · intro d size₁ size₂
    have eq := order_split d pair.odd.pos hs ht
    rw [card_image_of_injOn a.2.1,card_image_of_injOn b.2.1] at eq
    exact eq.trans_le (Nat.add_le_add ((upper size₁ size₂).2 d) cap)
  rintro ⟨x,hx,y,hy,ne⟩
  have hit := ratio_pair.mpr ⟨A x,mem_image_of_mem A hx,A y,mem_image_of_mem A hy,rfl⟩
  have d : Disjoint (S.image A) (T.image A) := by
    apply disjoint_left.mpr
    intro z hz hw
    have one := div_self (letter_ne_zero pair.hk (hs z hz))
    have mem := ratio_pair.mpr ⟨z,hz,z,hw,one⟩
    exact ne ((common _ hit _ mem).trans (one_pow _))
  have eq := order_split d pair.odd.pos hs ht
  rw [card_image_of_injOn a.2.1,card_image_of_injOn b.2.1] at eq
  exact eq.trans_le (Nat.add_le_add (off ⟨_,hit,ne⟩) cap)

end Order19

end ConductorDescent.Statements
