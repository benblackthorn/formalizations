module

public import Cyc22IntegralCross
public import Cyc22IntegralOrientation

/-! Construct the monic vanishing polynomial and its first trace on each actual residue set. -/

public section

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
namespace IntegralJet

private def appendRoot (x : F) (a : ℕ → F) : ℕ → F
  | 0 => -(x * a 0)
  | n + 1 => a n - x * a (n + 1)

private theorem append_eval (x z : F) (a : ℕ → F) (n : ℕ) :
    view (appendRoot x a) (n + 1) z =
      z * view a n z - x * view a (n + 1) z := by
  induction n with
  | zero =>
    rw [view_one, view_one, show view a 0 z = 0 by simp [view], appendRoot]
    ring
  | succ n ih =>
    rw [view_step _ (n + 1), ih, appendRoot, view_step a (n + 1), view_step a n,
      pow_succ z n]
    ring

/-- Leading, trace and product constraints on a coefficient family. -/
structure ProductData (W : Keys) (n : ℕ) (a : ℕ → F) : Prop where
  top : a n = 1
  trace : 0 < n → a (n - 1) = -total W
  above : ∀ k, n < k → a k = 0
  zeros : ∀ z ∈ W, view a (n + 1) z = 0

private theorem insert_product {W : Keys} {x : F} (hx : x ∉ W)
    {a : ℕ → F} {n : ℕ} (hn : W.card = n) (p : ProductData W n a) :
    ProductData (insert x W) (n + 1) (appendRoot x a) := by
  have he : total (insert x W) = x + total W := by rw [total,total,Finset.sum_insert hx]
  constructor
  · rw [appendRoot, p.top, p.above _ (by omega : n < n + 1), mul_zero, sub_zero]
  · intro _
    rw [Nat.add_sub_cancel, he]
    cases n with
    | zero =>
      rw [appendRoot, p.top]
      have hz : total W = 0 := by simp [Finset.card_eq_zero.mp hn, total]
      rw [hz]
      ring
    | succ n =>
      have et : a n = -total W := p.trace (by omega)
      rw [appendRoot, et, p.top]
      ring
  · intro k hk
    cases k with
    | zero => omega
    | succ k =>
      rw [appendRoot, p.above k (by omega), p.above (k + 1) (by omega)]
      ring
  · intro z hz
    rw [append_eval, view_step a (n + 1), p.above _ (by omega : n < n + 1)]
    rcases Finset.mem_insert.mp hz with rfl | hz
    · ring
    · rw [p.zeros z hz]
      ring

theorem product_data (W : Keys) :
    ∃ a : ℕ → F, ProductData W W.card a := by
  induction W using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty]
    refine ⟨fun i => if i = 0 then 1 else 0, ?_, ?_, ?_, ?_⟩
    · rfl
    · omega
    · intro i hi
      exact ite_eq_right (ne_of_gt hi)
    · simp
  | @insert x W hx ih =>
    obtain ⟨a, ha⟩ := ih
    rw [Finset.card_insert_of_notMem hx]
    exact ⟨appendRoot x a, insert_product hx rfl ha⟩

end IntegralJet
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
