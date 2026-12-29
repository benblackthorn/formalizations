module

public import BHT11DirectCharacters

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

public section

/- Use the existing cyclic and slice character sums on the actual spike. -/
namespace BHT11Direct.SpikeCheck
open BHT11Levels (Axis)
open BHT11Direct.Sectors
open scoped ComplexConjugate

variable {q p r : ℕ} [NeZero q] [NeZero p] {ζ η : ℂ}

/-- Separate the first residue coordinate from the remaining residue and word. -/
private def repack (q p r : ℕ) : Axis q p r ≃ ZMod q × (ZMod q × Word p r) where
  toFun j := (j.1.1, j.1.2, j.2)
  invFun j := ((j.1, j.2.1), j.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem row_factor (χ : Characters q p ζ η) (s z t w : ZMod q) (h g : Word p r) :
    (∑ j, H q p r ζ η ((s,z),h) j * conj (H q p r ζ η ((t,w),g) j)) =
      (∑ k : ZMod q, phase ζ ((z-w)*k + (spike s k - spike t k))) *
      (∑ v : ZMod q × Word p r, (χ.slice r).pair (s-t,h-g) v) := by
  let A (k : ZMod q) := phase ζ ((z-w)*k + (spike s k - spike t k))
  calc
    _ = ∑ j : ZMod q × (ZMod q × Word p r),
          A j.1 * (χ.slice r).pair (s-t,h-g) j.2 := by
      refine Fintype.sum_equiv (repack q p r) _ _ ?_
      rintro ⟨⟨k,y⟩,x⟩
      have base : digit s z k y - digit t w k y =
          ((z-w)*k + (spike s k - spike t k)) + (s-t)*y := by
        unfold digit
        ring
      have clk : dot h x - dot g x = dot (h-g) x := by
        simp only [dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
      change (phase ζ (digit s z k y) * phase η (dot h x)) *
          conj (phase ζ (digit t w k y) * phase η (dot g x)) =
        phase ζ ((z-w)*k + (spike s k - spike t k)) *
          (phase ζ ((s-t)*y) * phase η (dot (h-g) x))
      calc
        _ = (phase ζ (digit s z k y) * conj (phase ζ (digit t w k y))) *
            (phase η (dot h x) * conj (phase η (dot g x))) := by
          rw [map_mul]
          ring
        _ = _ := by
          rw [← χ.base.minus, ← χ.clock.minus, base, clk, χ.base.plus, mul_assoc]
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      simp only [Finset.mul_sum, A]

theorem off_rows (χ : Characters q p ζ η) (i l : Axis q p r) (ne : i ≠ l) :
    (∑ j, H q p r ζ η i j * conj (H q p r ζ η l j)) = 0 := by
  rcases i with ⟨⟨s,z⟩,h⟩
  rcases l with ⟨⟨t,w⟩,g⟩
  rw [row_factor χ]
  by_cases v : ((s-t,h-g) : ZMod q × Word p r) = 0
  · have e : s = t := sub_eq_zero.mp (congrArg Prod.fst v)
    have f : h = g := sub_eq_zero.mp (congrArg Prod.snd v)
    subst t
    subst g
    have d : z-w ≠ 0 := by
      intro eq
      exact ne (by rw [sub_eq_zero.mp eq])
    have zero : (∑ k : ZMod q, phase ζ ((z-w)*k)) = 0 := χ.cyclic.vanish (z-w) d
    simp only [sub_self, add_zero, zero, zero_mul]
  · rw [(χ.slice r).vanish _ v, mul_zero]

theorem transpose (q p r : ℕ) (ζ η : ℂ) (i j : Axis q p r) :
    H q p r ζ η i j = H q p r ζ η j i := by
  rcases i with ⟨⟨s,z⟩,h⟩
  rcases j with ⟨⟨k,y⟩,x⟩
  have e : spike s k = spike k s := by
    by_cases hs : s = 0 <;> by_cases hk : k = 0 <;> simp [spike, hit, hs, hk]
  have d : digit s z k y = digit k y s z := by
    unfold digit
    rw [e]
    ring
  have c : dot h x = dot x h := by
    unfold dot
    exact Finset.sum_congr rfl fun a _ => mul_comm (h a) (x a)
  change phase ζ (digit s z k y) * phase η (dot h x) =
    phase ζ (digit k y s z) * phase η (dot x h)
  rw [d, c]

omit [NeZero q] [NeZero p] in
theorem entry (χ : Characters q p ζ η) (i j : Axis q p r) :
    H q p r ζ η i j * conj (H q p r ζ η i j) = 1 := by
  let a := digit i.1.1 i.1.2 j.1.1 j.1.2
  let b := dot i.2 j.2
  change (phase ζ a * phase η b) * conj (phase ζ a * phase η b) = 1
  calc
    _ = (phase ζ a * conj (phase ζ a)) * (phase η b * conj (phase η b)) := by
      rw [map_mul]
      ring
    _ = 1 := by
      rw [← χ.base.minus, ← χ.clock.minus, sub_self, sub_self,
        χ.base.at_zero, χ.clock.at_zero, one_mul]

theorem rows (χ : Characters q p ζ η) (i l : Axis q p r) :
    (∑ j, H q p r ζ η i j * conj (H q p r ζ η l j)) =
      if i = l then (Fintype.card (Axis q p r) : ℂ) else 0 := by
  by_cases e : i = l
  · subst l
    simp [entry χ]
  · rw [ite_eq_right e]
    exact off_rows χ i l e

theorem columns (χ : Characters q p ζ η) (i l : Axis q p r) :
    (∑ j, H q p r ζ η j i * conj (H q p r ζ η j l)) =
      if i = l then (Fintype.card (Axis q p r) : ℂ) else 0 := by
  rw [← rows χ i l]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [transpose q p r ζ η j i, transpose q p r ζ η j l]

theorem balanced (χ : Characters q p ζ η) (r : ℕ) :
    BHT11Amplify.hadamard (H q p r ζ η) := by
  refine ⟨entry χ, ?_, off_rows χ⟩
  intro i
  simp [entry χ]

end BHT11Direct.SpikeCheck
